/-
Copyright (c) 2026 ReasLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ThreshMon.Basic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Mantel's theorem and Lemma 3 of Section 4

This file proves:

* **Mantel's theorem** (`ThreshMon.mantel`): a triangle-free graph on `N` vertices has at most
  `N²/4` edges.  We derive it from Mathlib's Turán theorem (`turanNumber_two`).

* **Lemma 3** (`ThreshMon.Lin.Circuit.L3.lemma3`): a lower bound
  `C⁺(A) ≥ n + 2√(n − 2m + 3) − 5` for the `{∨}`-complexity of a Boolean matrix `A` of size
  `n × 2m` (`n > 2m`) with no zero columns, no row having `1`s in both columns of a *pair*
  `{2j, 2j+1}`, and whose every two-row Boolean sum contains a whole pair
  (this is Sergeev's Lemma 3 of Section 4).

The proof counts the operand support-graph of a binary `{∨}`-circuit: it is triangle-free (so the
sub-graph on the weight-`≥2` operands `B1` has at most `|B1|²/4` edges by Mantel's theorem), and no
vertex has more than `2` neighbours among the weight-`1` operands `B0` (a local "partner" argument).
This yields `|B1| ≥ 2√(n − 2m + 3) − 4`, and adding the `n−1` outer OR-gates gives the bound.

## Conventions

Column pair `j` (for `j : Fin m`) consists of the columns `2j` and `2j+1` (0-indexed), i.e.
`pairCol j 0 = 2j` and `pairCol j 1 = 2j+1`.  This is the paper's pairs `{2i−1, 2i}` (1-indexed).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace ThreshMon

/-! ## Mantel's theorem -/

/-- **Mantel's theorem.** A triangle-free graph on `N` vertices has at most `N²/4` edges. -/
theorem mantel {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) :
    G.edgeFinset.card ≤ Fintype.card V ^ 2 / 4 := by
  have h := SimpleGraph.CliqueFree.card_edgeFinset_le (G := G) (r := 2) hG
  rwa [SimpleGraph.turanNumber_two] at h

namespace Lin

/-! ## Column pairs -/

/-- The `s`-th column (`s = 0` or `1`) of the `j`-th column pair. -/
def pairCol {m : ℕ} (j : Fin m) (s : Fin 2) : Fin (2 * m) :=
  ⟨2 * j.1 + s.1, by have := j.2; have := s.2; omega⟩

theorem pairCol_val {m : ℕ} (j : Fin m) (s : Fin 2) : (pairCol j s).1 = 2 * j.1 + s.1 := rfl

theorem pairCol_ne {m : ℕ} (j : Fin m) : pairCol j 0 ≠ pairCol j 1 := by
  intro h; have := congrArg Fin.val h; rw [pairCol_val, pairCol_val] at this; omega

/-- The pair index `⌊c/2⌋` of a column. -/
def pidx {m : ℕ} (c : Fin (2 * m)) : Fin m := ⟨c.1 / 2, by have := c.2; omega⟩

theorem pidx_val {m : ℕ} (c : Fin (2 * m)) : (pidx c).1 = c.1 / 2 := rfl

theorem pidx_pairCol {m : ℕ} (j : Fin m) (s : Fin 2) : pidx (pairCol j s) = j := by
  apply Fin.ext; rw [pidx_val, pairCol_val]; omega

/-- **Two columns with the same pair index** are either equal or the two sides of that pair. -/
theorem same_pidx_cases {m : ℕ} {a b : Fin (2 * m)} (h : pidx a = pidx b) :
    a = b ∨ (∃ j : Fin m, a = pairCol j 0 ∧ b = pairCol j 1) ∨
      (∃ j : Fin m, a = pairCol j 1 ∧ b = pairCol j 0) := by
  by_cases hab : a = b
  · exact Or.inl hab
  · right
    have hv : a.1 / 2 = b.1 / 2 := by
      have := congrArg Fin.val h; rwa [pidx_val, pidx_val] at this
    have ha2 : a.1 % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hb2 : b.1 % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hae : a.1 = 2 * (a.1 / 2) + a.1 % 2 := by omega
    have hbe : b.1 = 2 * (b.1 / 2) + b.1 % 2 := by omega
    have hmod : a.1 % 2 ≠ b.1 % 2 := by
      intro he; apply hab; apply Fin.ext; omega
    set j : Fin m := ⟨a.1 / 2, by have := a.2; omega⟩ with hj
    have hjv : j.1 = a.1 / 2 := rfl
    rcases Nat.lt_or_gt_of_ne hmod with hlt | hlt
    · left
      refine ⟨j, ?_, ?_⟩ <;> apply Fin.ext <;> rw [pairCol_val] <;> simp only [hjv] <;> omega
    · right
      refine ⟨j, ?_, ?_⟩ <;> apply Fin.ext <;> rw [pairCol_val] <;> simp only [hjv] <;> omega

/-- Every column is one side of its own pair. -/
theorem pairCol_pidx {m : ℕ} (c : Fin (2*m)) :
    c = pairCol (pidx c) 0 ∨ c = pairCol (pidx c) 1 := by
  have ha2 : c.1 % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hce : c.1 = 2 * (c.1 / 2) + c.1 % 2 := by omega
  rcases Nat.eq_zero_or_pos (c.1 % 2) with h | h
  · left; apply Fin.ext; rw [pairCol_val, pidx_val]; omega
  · right; apply Fin.ext; rw [pairCol_val, pidx_val]; omega

end Lin
end ThreshMon

namespace ThreshMon
namespace Lin

/-! ## The two columns of a pair, as a `Finset` -/

/-- The two columns of the `j`-th pair. -/
def pcols {m : ℕ} (j : Fin m) : Finset (Fin (2 * m)) := {pairCol j 0, pairCol j 1}

theorem pcols_card {m : ℕ} (j : Fin m) : (pcols j).card = 2 :=
  Finset.card_pair (pairCol_ne j)

theorem mem_pcols {m : ℕ} (c : Fin (2 * m)) (j : Fin m) :
    c ∈ pcols j ↔ c = pairCol j 0 ∨ c = pairCol j 1 := by
  simp [pcols]

theorem mem_pcols_pidx {m : ℕ} (c : Fin (2 * m)) : c ∈ pcols (pidx c) := by
  rw [mem_pcols]; exact pairCol_pidx c

/-- A finset of columns is *pair-free*: it does not contain both columns of any pair. -/
def PairFree {m : ℕ} (S : Finset (Fin (2 * m))) : Prop :=
  ∀ j : Fin m, ¬ (pairCol j 0 ∈ S ∧ pairCol j 1 ∈ S)

/-- **Three pair-free sets can't have their pairwise unions pair-free while a full pair lies in the
triple union.** This is the combinatorial heart of the triangle-freeness of the operand graph. -/
theorem three_pairfree_contra {m : ℕ} {u v w : Finset (Fin (2*m))}
    (hu : PairFree u) (hv : PairFree v) (hw : PairFree w)
    (huv : PairFree (u ∪ v)) (huw : PairFree (u ∪ w)) (hvw : PairFree (v ∪ w))
    {j : Fin m} (h0 : pairCol j 0 ∈ u ∪ v ∪ w) (h1 : pairCol j 1 ∈ u ∪ v ∪ w) : False := by
  simp only [Finset.mem_union] at h0 h1
  rcases h0 with (hau | hav) | haw <;> rcases h1 with (hbu | hbv) | hbw
  · exact hu j ⟨hau, hbu⟩
  · exact huv j ⟨Finset.mem_union_left _ hau, Finset.mem_union_right _ hbv⟩
  · exact huw j ⟨Finset.mem_union_left _ hau, Finset.mem_union_right _ hbw⟩
  · exact huv j ⟨Finset.mem_union_right _ hav, Finset.mem_union_left _ hbu⟩
  · exact hv j ⟨hav, hbv⟩
  · exact hvw j ⟨Finset.mem_union_left _ hav, Finset.mem_union_right _ hbw⟩
  · exact huw j ⟨Finset.mem_union_right _ haw, Finset.mem_union_left _ hbu⟩
  · exact hvw j ⟨Finset.mem_union_right _ haw, Finset.mem_union_left _ hbv⟩
  · exact hw j ⟨haw, hbw⟩

/-- Among the two-element set `pcols j`, two elements distinct from a third must coincide. -/
theorem eq_of_mem_pcols {m : ℕ} {j : Fin m} {a b c : Fin (2 * m)}
    (ha : a ∈ pcols j) (hb : b ∈ pcols j) (hc : c ∈ pcols j) (hac : a ≠ c) (hbc : b ≠ c) :
    a = b := by
  rw [mem_pcols] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    first | rfl | exact absurd rfl hac | exact absurd rfl hbc

namespace Circuit
open MatrixFacts
variable {n m : ℕ}

def PairTransversal (A : BMat n (2 * m)) : Prop :=
  ∀ (i : Fin n) (j : Fin m), ¬ (A i (pairCol j 0) = true ∧ A i (pairCol j 1) = true)

def PairCovering (A : BMat n (2 * m)) : Prop :=
  ∀ (i i' : Fin n), i ≠ i' →
    ∃ j : Fin m,
      (A i (pairCol j 0) = true ∨ A i' (pairCol j 0) = true) ∧
      (A i (pairCol j 1) = true ∨ A i' (pairCol j 1) = true)

variable {A : BMat n (2*m)}

/-- The support of a row, as a statement `A i c = true`. -/
theorem pairFree_rowSupport (h : PairTransversal A) (i : Fin n) :
    ∀ j, ¬ (pairCol j 0 ∈ rowSupport A i ∧ pairCol j 1 ∈ rowSupport A i) := by
  intro j hj
  exact h i j ⟨(mem_rowSupport A i _).mp hj.1, (mem_rowSupport A i _).mp hj.2⟩

theorem mem_of_subset_true {i i' : Fin n}
    (hsub : rowSupport A i ⊆ rowSupport A i') {c : Fin (2*m)} (h : A i c = true) :
    A i' c = true :=
  (mem_rowSupport A i' c).mp (hsub ((mem_rowSupport A i c).mpr h))

theorem rows_incomparable (htrans : PairTransversal A) (hcover : PairCovering A) :
    RowsIncomparable A := by
  intro i i' hne hle
  have hsub : rowSupport A i ⊆ rowSupport A i' := rowSupport_subset_of_le A hle
  obtain ⟨j, h0, h1⟩ := hcover i i' hne
  exact htrans i' j ⟨h0.elim (mem_of_subset_true hsub) id,
    h1.elim (mem_of_subset_true hsub) id⟩

theorem no_zero_rows (hn : 2 ≤ n) (htrans : PairTransversal A) (hcover : PairCovering A) :
    ∀ i, rowSupport A i ≠ ∅ :=
  no_zero_row (rows_incomparable htrans hcover) (by omega)

/-- **Two weight-1 rows occupy one common column pair.** If row `i` is `true` only at `c` and row `i'`
only at `c'`, then (when `c ≠ c'`) the covering condition forces `c` and `c'` to share a pair. -/
theorem two_light_same_pair (htrans : PairTransversal A) (hcover : PairCovering A)
    {i i' : Fin n} (hne : i ≠ i') {c c' : Fin (2*m)} (hcc' : c ≠ c')
    (hc : ∀ x, A i x = true → x = c) (hc' : ∀ x, A i' x = true → x = c') :
    pidx c = pidx c' := by
  obtain ⟨j, h0, h1⟩ := hcover i i' hne
  have e0 : pairCol j 0 = c ∨ pairCol j 0 = c' :=
    h0.elim (fun hh => Or.inl (hc (pairCol j 0) hh)) (fun hh => Or.inr (hc' (pairCol j 0) hh))
  have e1 : pairCol j 1 = c ∨ pairCol j 1 = c' :=
    h1.elim (fun hh => Or.inl (hc (pairCol j 1) hh)) (fun hh => Or.inr (hc' (pairCol j 1) hh))
  have disj := pairCol_ne j
  rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1
  · exact absurd (e0.trans e1.symm) disj
  · rw [← e0, ← e1]; exact (pidx_pairCol j 0).trans (pidx_pairCol j 1).symm
  · rw [← e0, ← e1]; exact (pidx_pairCol j 1).trans (pidx_pairCol j 0).symm
  · exact absurd (e0.trans e1.symm) disj

/-- Helper: if `c, c'` are the two sides of pair `u` (`pidx c = pidx c' = u`, `c ≠ c'`), and a pair `t`
contains `c`, then `t = u`. -/
theorem pairidx_of_mem {c : Fin (2*m)} {t : Fin m} (h : c ∈ pcols t) : t = pidx c := by
  rcases (mem_pcols c t).mp h with h | h
  · rw [h]; exact (pidx_pairCol t 0).symm
  · rw [h]; exact (pidx_pairCol t 1).symm

/-- Helper: in a pair containing `c`, the "other" column is determined. Given `x ∈ pcols u`,
`c ∈ pcols u`, `x ≠ c`, and that `c, c'` are the two distinct sides (`pidx c = pidx c'`), `x = c'`. -/
theorem other_eq {c c' : Fin (2*m)} {u : Fin m} (hu : pidx c = u) (hc'u : pidx c' = u)
    (hcc' : c ≠ c') {x : Fin (2*m)} (hx : x ∈ pcols u) (hxc : x ≠ c) : x = c' := by
  have hc_mem : c ∈ pcols u := by rw [← hu]; exact mem_pcols_pidx c
  have hc'_mem : c' ∈ pcols u := by rw [← hc'u]; exact mem_pcols_pidx c'
  exact eq_of_mem_pcols hx hc'_mem hc_mem hxc hcc'.symm

/-- Symmetric form: if `x ∈ pcols u` and `x ≠ c'` where `c, c'` are the two sides of `u = pidx c`,
then `x = c`. -/
theorem other_eq' {c c' : Fin (2*m)} {u : Fin m} (hu : pidx c = u) (hc'u : pidx c' = u)
    (hcc' : c ≠ c') {x : Fin (2*m)} (hx : x ∈ pcols u) (hxc : x ≠ c') : x = c := by
  have hc_mem : c ∈ pcols u := by rw [← hu]; exact mem_pcols_pidx c
  have hc'_mem : c' ∈ pcols u := by rw [← hc'u]; exact mem_pcols_pidx c'
  exact eq_of_mem_pcols hx hc_mem hc'_mem hxc hcc'

/-- **At most one row of weight 1** (`n ≥ 3`). -/
theorem at_most_one_light (hn : 3 ≤ n) (htrans : PairTransversal A) (hcover : PairCovering A) :
    (lightRows A).card ≤ 1 := by
  classical
  rcases Nat.lt_or_ge (lightRows A).card 2 with h | h
  · omega
  obtain ⟨i, hi, i', hi', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (lightRows A).card)
  have hic : (rowSupport A i).card = 1 := (mem_lightRows A i).mp hi
  have hic' : (rowSupport A i').card = 1 := (mem_lightRows A i').mp hi'
  obtain ⟨c, hc0⟩ := Finset.card_eq_one.mp hic
  obtain ⟨c', hc0'⟩ := Finset.card_eq_one.mp hic'
  have hc : ∀ x, A i x = true → x = c := by
    intro x hx
    have hx' : x ∈ rowSupport A i := (mem_rowSupport A i x).mpr hx
    rw [hc0] at hx'; exact Finset.mem_singleton.mp hx'
  have hc' : ∀ x, A i' x = true → x = c' := by
    intro x hx
    have hx' : x ∈ rowSupport A i' := (mem_rowSupport A i' x).mpr hx
    rw [hc0'] at hx'; exact Finset.mem_singleton.mp hx'
  have hcc' : c ≠ c' := by
    intro he
    have hs : rowSupport A i = rowSupport A i' := by rw [hc0, hc0', he]
    exact rows_incomparable htrans hcover i i' hne (le_of_rowSupport_subset A (le_of_eq hs))
  have hpair : pidx c = pidx c' := two_light_same_pair htrans hcover hne hcc' hc hc'
  -- third row k
  have hex : ∃ k : Fin n, k ≠ i ∧ k ≠ i' := by
    by_contra hc3
    have hall : ∀ x : Fin n, x = i ∨ x = i' := by
      intro x
      by_cases hxi : x = i
      · exact Or.inl hxi
      · by_cases hxi' : x = i'
        · exact Or.inr hxi'
        · exact absurd ⟨x, hxi, hxi'⟩ hc3
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ ({i, i'} : Finset (Fin n)) := by
      intro x _; rcases hall x with h | h <;> simp [h]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hne] at this
    omega
  obtain ⟨k, hki, hki'⟩ := hex
  -- From covering (k, i): a pair t whose columns are each `c` or `A k true`.
  -- Since c ∈ pcols t (one column is c), t = pidx c. The OTHER column of pair t is c' (≠ c) and,
  -- not being c, must be A k true.
  obtain ⟨t, g0, g1⟩ := hcover k i hki
  have ht : ∀ s : Fin 2, pairCol t s = c ∨ A k (pairCol t s) = true := by
    intro s
    have hcol : A k (pairCol t s) = true ∨ A i (pairCol t s) = true := by
      have hs : s = 0 ∨ s = 1 := by have := s.2; omega
      rcases hs with rfl | rfl
      · exact g0
      · exact g1
    exact hcol.elim Or.inr (fun hh => Or.inl (hc _ hh))
  -- at least one column of t is c
  have hct : c ∈ pcols t := by
    have : pairCol t 0 = c ∨ pairCol t 1 = c ∨ (A k (pairCol t 0) = true ∧ A k (pairCol t 1) = true) := by
      rcases (ht 0) with h | h
      · exact Or.inl h
      · rcases (ht 1) with h1' | h1'
        · exact Or.inr (Or.inl h1')
        · exact Or.inr (Or.inr ⟨h, h1'⟩)
    rcases this with h | h | h
    · rw [mem_pcols]; left; exact h.symm
    · rw [mem_pcols]; right; exact h.symm
    · exact absurd h (htrans k t)
  have htu : t = pidx c := pairidx_of_mem hct
  -- the two columns of t are c and c'; pick the one ≠ c, it's A k true
  have hck' : A k c' = true := by
    rcases pairCol_pidx c with hc0u | hc0u
    · have hcol1_ne : pairCol t 1 ≠ c := by
        rw [hc0u, htu]; exact (pairCol_ne (pidx c)).symm
      have hk : A k (pairCol t 1) = true := (ht 1).resolve_left hcol1_ne
      have htu' : pcols t = pcols (pidx c) := by rw [htu]
      have hmem : pairCol t 1 ∈ pcols (pidx c) := by rw [← htu']; exact (mem_pcols _ t).mpr (Or.inr rfl)
      have heq : pairCol t 1 = c' := other_eq (u := pidx c) rfl hpair.symm hcc' hmem hcol1_ne
      rwa [heq] at hk
    · have hcol0_ne : pairCol t 0 ≠ c := by
        rw [hc0u, htu]; exact pairCol_ne (pidx c)
      have hk : A k (pairCol t 0) = true := (ht 0).resolve_left hcol0_ne
      have htu' : pcols t = pcols (pidx c) := by rw [htu]
      have hmem : pairCol t 0 ∈ pcols (pidx c) := by rw [← htu']; exact (mem_pcols _ t).mpr (Or.inl rfl)
      have heq : pairCol t 0 = c' := other_eq (u := pidx c) rfl hpair.symm hcc' hmem hcol0_ne
      rwa [heq] at hk
  have hck : A k c = true := by
    obtain ⟨t2, g0', g1'⟩ := hcover k i' hki'
    have ht2 : ∀ s : Fin 2, pairCol t2 s = c' ∨ A k (pairCol t2 s) = true := by
      intro s
      have hcol : A k (pairCol t2 s) = true ∨ A i' (pairCol t2 s) = true := by
        have hs : s = 0 ∨ s = 1 := by have := s.2; omega
        rcases hs with rfl | rfl
        · exact g0'
        · exact g1'
      exact hcol.elim Or.inr (fun hh => Or.inl (hc' _ hh))
    have hct2 : c' ∈ pcols t2 := by
      have : pairCol t2 0 = c' ∨ pairCol t2 1 = c' ∨ (A k (pairCol t2 0) = true ∧ A k (pairCol t2 1) = true) := by
        rcases (ht2 0) with h | h
        · exact Or.inl h
        · rcases (ht2 1) with h1' | h1'
          · exact Or.inr (Or.inl h1')
          · exact Or.inr (Or.inr ⟨h, h1'⟩)
      rcases this with h | h | h
      · rw [mem_pcols]; left; exact h.symm
      · rw [mem_pcols]; right; exact h.symm
      · exact absurd h (htrans k t2)
    have ht2u : t2 = pidx c' := pairidx_of_mem hct2
    rcases pairCol_pidx c' with hc0u | hc0u
    · have hcol1_ne : pairCol t2 1 ≠ c' := by
        rw [hc0u, ht2u]; exact (pairCol_ne (pidx c')).symm
      have hk : A k (pairCol t2 1) = true := (ht2 1).resolve_left hcol1_ne
      have htu' : pcols t2 = pcols (pidx c) := by rw [ht2u, hpair.symm]
      have hmem : pairCol t2 1 ∈ pcols (pidx c) := by rw [← htu']; exact (mem_pcols _ t2).mpr (Or.inr rfl)
      have heq : pairCol t2 1 = c := other_eq' (u := pidx c) rfl hpair.symm hcc' hmem hcol1_ne
      rwa [heq] at hk
    · have hcol0_ne : pairCol t2 0 ≠ c' := by
        rw [hc0u, ht2u]; exact pairCol_ne (pidx c')
      have hk : A k (pairCol t2 0) = true := (ht2 0).resolve_left hcol0_ne
      have htu' : pcols t2 = pcols (pidx c) := by rw [ht2u, hpair.symm]
      have hmem : pairCol t2 0 ∈ pcols (pidx c) := by rw [← htu']; exact (mem_pcols _ t2).mpr (Or.inl rfl)
      have heq : pairCol t2 0 = c := other_eq' (u := pidx c) rfl hpair.symm hcc' hmem hcol0_ne
      rwa [heq] at hk
  -- A k c and A k c' both true; c, c' are the two columns of pair (pidx c) -> full pair
  -- normalize: c and c' are `pairCol (pidx c) s` for s ∈ {0,1}, distinct, hence the two sides.
  obtain ⟨sc, hsc⟩ : ∃ sc : Fin 2, c = pairCol (pidx c) sc := by
    rcases pairCol_pidx c with h | h; exact ⟨0, h⟩; exact ⟨1, h⟩
  obtain ⟨sc', hsc'⟩ : ∃ sc' : Fin 2, c' = pairCol (pidx c) sc' := by
    rcases pairCol_pidx c' with h | h
    · exact ⟨0, by rw [h, hpair]⟩
    · exact ⟨1, by rw [h, hpair]⟩
  have hne_sc : sc ≠ sc' := by
    intro he
    apply hcc'
    rw [hsc, hsc', he]
  have : sc = 0 ∧ sc' = 1 ∨ sc = 1 ∧ sc' = 0 := by
    have a := sc.2; have b := sc'.2; omega
  rw [hsc] at hck; rw [hsc'] at hck'
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso; rw [h1] at hck; rw [h2] at hck'
    exact htrans k (pidx c) ⟨by rw [← hck], by rw [← hck']⟩
  · exfalso; rw [h1] at hck; rw [h2] at hck'
    exact htrans k (pidx c) ⟨by rw [← hck'], by rw [← hck]⟩

end Circuit
end Lin
end ThreshMon

namespace ThreshMon

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sum_inter_comm (B0 B1 : Finset V) :
    ∑ b ∈ B0, (G.neighborFinset b ∩ B1).card = ∑ v ∈ B1, (G.neighborFinset v ∩ B0).card := by
  classical
  have lhs : ∑ b ∈ B0, (G.neighborFinset b ∩ B1).card
      = ∑ b ∈ B0, ∑ v ∈ B1, (if G.Adj b v then 1 else 0 : ℕ) := by
    apply Finset.sum_congr rfl; intro b _
    rw [← Finset.card_filter]; congr 1; ext v
    simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_comm]
  have rhs : ∑ v ∈ B1, (G.neighborFinset v ∩ B0).card
      = ∑ v ∈ B1, ∑ b ∈ B0, (if G.Adj v b then 1 else 0 : ℕ) := by
    apply Finset.sum_congr rfl; intro v _
    rw [← Finset.card_filter]; congr 1; ext b
    simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_comm]
  rw [lhs, rhs, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro b _
  by_cases h : G.Adj b v
  · rw [if_pos h, if_pos (G.adj_symm h)]
  · rw [if_neg h, if_neg (fun hv => h (G.adj_symm hv))]


/-- Cross-edge sum bound: `∑_{b∈B0} #(nbhd b ∩ B1) ≤ 2 |B1|` given every vertex has ≤ 2 neighbours
in `B0` (applied to the `B1` side via symmetry). -/
theorem cross_le (B0 B1 : Finset V)
    (hdeg0 : ∀ v : V, (G.neighborFinset v ∩ B0).card ≤ 2) :
    ∑ b ∈ B0, (G.neighborFinset b ∩ B1).card ≤ 2 * B1.card := by
  rw [sum_inter_comm G B0 B1]
  have := Finset.sum_le_sum (fun v (_ : v ∈ B1) => hdeg0 v)
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm] at this
  exact this



theorem induce_degree (B : Finset V) (b : V) (hb : b ∈ B) :
    (G.induce (↑B : Set V)).degree ⟨b, hb⟩ = (G.neighborFinset b ∩ B).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  -- bijection between (neighborFinset in induced) and (neighborFinset b ∩ B)
  refine Finset.card_bij (fun (x : ↥(↑B:Set V)) _ => (x : V)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    rw [SimpleGraph.mem_neighborFinset] at hx
    exact ⟨hx, x.2⟩
  · intro x _ y _ h; exact Subtype.ext h
  · intro y hy
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
    refine ⟨⟨y, hy.2⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hy.1

theorem twice_eWithin (B : Finset V) :
    2 * {e ∈ G.edgeFinset | e.toFinset ⊆ B}.card = ∑ b ∈ B, (G.neighborFinset b ∩ B).card := by
  classical
  rw [SimpleGraph.card_filter_edgeFinset_toFinset_subset B]
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges (G := G.induce (↑B : Set V))]
  have hin : ∀ v : ↥(↑B : Set V), (G.induce (↑B : Set V)).degree v = (G.neighborFinset ↑v ∩ B).card := by
    intro v; exact induce_degree G B ↑v v.2
  rw [Finset.sum_congr rfl (fun v _ => hin v)]
  conv_rhs => rw [← Finset.sum_attach (s := B)]
  apply Finset.sum_congr rfl
  intro x _
  rfl


variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `#(not within B) = #E − #(within B)`. -/
theorem card_not_within (B : Finset V) :
    {e ∈ G.edgeFinset | ¬ e.toFinset ⊆ B}.card
      = G.edgeFinset.card - {e ∈ G.edgeFinset | e.toFinset ⊆ B}.card := by
  classical
  have := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e : Sym2 V => e.toFinset ⊆ B)
  omega


/-- Degree splits as `#(nbhd∩B0) + #(nbhd∩B1)` when `B0 ∪ B1 = univ`. -/
theorem degree_decomp {B0 B1 : Finset V} (hB1 : B1 = Finset.univ \ B0) (b : V) :
    G.degree b = (G.neighborFinset b ∩ B0).card + (G.neighborFinset b ∩ B1).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hd : Disjoint (G.neighborFinset b ∩ B0) (G.neighborFinset b ∩ B1) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    rw [Finset.mem_inter] at hx hx'
    simp only [hB1, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx'
    exact hx'.2 hx.2
  rw [← Finset.card_union_of_disjoint hd]; congr 1; ext x
  simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
  constructor
  · intro hh; by_cases h0 : x ∈ B0
    · exact Or.inl ⟨hh, h0⟩
    · exact Or.inr ⟨hh, by simp only [hB1, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact h0⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h

/-- The key partition. -/
theorem edge_partition (B0 : Finset V) :
    G.edgeFinset.card + {e ∈ G.edgeFinset | e.toFinset ⊆ B0}.card
      = {e ∈ G.edgeFinset | e.toFinset ⊆ (Finset.univ \ B0)}.card
        + ∑ b ∈ B0, G.degree b := by
  classical
  set B1 := Finset.univ \ B0 with hB1
  have hdisj : Disjoint B0 B1 := by
    rw [hB1, Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx'; exact hx' hx
  have hunion : B0 ∪ B1 = Finset.univ := by
    rw [hB1]; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ]; tauto
  have hsumall : ∑ b ∈ B0, G.degree b + ∑ b ∈ B1, G.degree b = 2 * G.edgeFinset.card := by
    rw [← Finset.sum_union hdisj, hunion, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hd0 : ∑ b ∈ B0, G.degree b = ∑ b ∈ B0, (G.neighborFinset b ∩ B0).card
      + ∑ b ∈ B0, (G.neighborFinset b ∩ B1).card := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b _
    exact degree_decomp G hB1 b
  have hd1 : ∑ b ∈ B1, G.degree b = ∑ b ∈ B1, (G.neighborFinset b ∩ B0).card
      + ∑ b ∈ B1, (G.neighborFinset b ∩ B1).card := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b _
    exact degree_decomp G hB1 b
  have heB0 := twice_eWithin G B0
  have heB1 := twice_eWithin G B1
  have hcross := sum_inter_comm G B0 B1
  omega

theorem graph_edge_bound (B0 : Finset V)
    (hfree : G.CliqueFree 3)
    (hdeg0 : ∀ v : V, (G.neighborFinset v ∩ B0).card ≤ 2) :
    G.edgeFinset.card ≤ (Fintype.card V - B0.card) ^ 2 / 4 + 2 * (Fintype.card V - B0.card) + B0.card := by
  classical
  set B1 := Finset.univ \ B0 with hB1
  have hB1card : B1.card = Fintype.card V - B0.card := by
    rw [hB1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hB1free : (G.induce (↑B1 : Set V)).CliqueFree 3 :=
    (SimpleGraph.cliqueFree_induce_iff (G := G) (↑B1 : Set V) 3).mpr hfree.cliqueFreeOn
  have heB1 : {e ∈ G.edgeFinset | e.toFinset ⊆ B1}.card ≤ B1.card ^ 2 / 4 := by
    rw [SimpleGraph.card_filter_edgeFinset_toFinset_subset B1]
    have := mantel (G.induce (↑B1 : Set V)) hB1free
    simpa using this
  have heB0 : {e ∈ G.edgeFinset | e.toFinset ⊆ B0}.card ≤ B0.card := by
    have h2 := twice_eWithin G B0
    have hsum : ∑ b ∈ B0, (G.neighborFinset b ∩ B0).card ≤ ∑ _b ∈ B0, 2 :=
      Finset.sum_le_sum (fun b _ => hdeg0 b)
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm] at hsum
    omega
  have hcross := cross_le G B0 B1 hdeg0
  have hpart := edge_partition G B0
  -- hpart : e + eB0 = {⊆ univ\B0}.card + ∑_{B0} deg ; and B1 = univ\B0 defeq
  have heB1' : {e ∈ G.edgeFinset | e.toFinset ⊆ (Finset.univ \ B0)}.card ≤ B1.card ^ 2 / 4 := by
    rw [← hB1]; exact heB1
  have hsumB0 : ∑ b ∈ B0, G.degree b = 2 * {e ∈ G.edgeFinset | e.toFinset ⊆ B0}.card
      + ∑ b ∈ B0, (G.neighborFinset b ∩ B1).card := by
    have hd0 : ∑ b ∈ B0, G.degree b = ∑ b ∈ B0, (G.neighborFinset b ∩ B0).card
        + ∑ b ∈ B0, (G.neighborFinset b ∩ B1).card := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b _
      exact degree_decomp G hB1 b
    have heB0eq := twice_eWithin G B0
    rw [hd0, heB0eq]
  have hcross' : ∑ b ∈ B0, (G.neighborFinset b ∩ B1).card ≤ 2 * B1.card := by
    rw [sum_inter_comm G B0 B1]
    have := Finset.sum_le_sum (fun v (_ : v ∈ B1) => hdeg0 v)
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm] at this; exact this
  rw [← hB1card]
  omega


end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

/-- Operand-support graph: vertices are all subsets of `Fin (2m)`, adjacent when `{u,v}` is the
operand pair of some heavy row. -/
noncomputable def opGraph (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) : SimpleGraph (Finset (Fin (2*m))) where
  Adj u v := u ≠ v ∧ ∃ i ∈ heavyRows A, Counting.opPairF hbin hρ i = {u, v}
  symm := ⟨fun u v ⟨hne, i, hi, hp⟩ => ⟨hne.symm, i, hi, by rw [hp, Finset.pair_comm]⟩⟩
  loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩

noncomputable instance opGraph_decidableRel (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    DecidableRel (opGraph A C ρ hbin hρ).Adj := fun u v => Classical.propDecidable _

/-- Operand supports satisfy `PairFree` (they are subsets of pair-free row supports). -/
theorem opL_pairFree (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (htrans : PairTransversal A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    {i : Fin n} : PairFree (Counting.opL (A := A) hbin hρ i) := by
  intro j hj
  by_cases h2 : 2 ≤ (rowSupport A i).card
  · have hsub := (Counting.opL_ssubset hbin hρ h2).subset
    have hj' : pairCol j 0 ∈ Counting.opL hbin hρ i ∧ pairCol j 1 ∈ Counting.opL hbin hρ i := hj
    exact pairFree_rowSupport htrans i j ⟨hsub hj'.1, hsub hj'.2⟩
  · unfold Counting.opL at hj
    rw [dif_neg h2] at hj
    exact absurd hj.1 (Finset.notMem_empty _)

theorem opR_pairFree (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (htrans : PairTransversal A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    {i : Fin n} : PairFree (Counting.opR (A := A) hbin hρ i) := by
  intro j hj
  by_cases h2 : 2 ≤ (rowSupport A i).card
  · have hsub := (Counting.opR_ssubset hbin hρ h2).subset
    have hj' : pairCol j 0 ∈ Counting.opR hbin hρ i ∧ pairCol j 1 ∈ Counting.opR hbin hρ i := hj
    exact pairFree_rowSupport htrans i j ⟨hsub hj'.1, hsub hj'.2⟩
  · unfold Counting.opR at hj
    rw [dif_neg h2] at hj
    exact absurd hj.1 (Finset.notMem_empty _)

end L3
end Circuit

/-- **Partners lemma.** If `S` is pair-free, and `S∪{c1}`, `S∪{c2}` are pair-free, and `S∪{c1,c2}`
contains a whole pair `{pairCol j 0, pairCol j 1}`, then `{c1,c2} = pcols j`. -/
theorem partners_of_pair {m : ℕ} {S : Finset (Fin (2*m))} {c1 c2 : Fin (2*m)} {j : Fin m}
    (hS : PairFree S) (h1 : PairFree (insert c1 S)) (h2 : PairFree (insert c2 S))
    (hp0 : pairCol j 0 ∈ insert c1 (insert c2 S)) (hp1 : pairCol j 1 ∈ insert c1 (insert c2 S)) :
    ({c1, c2} : Finset (Fin (2*m))) = {pairCol j 0, pairCol j 1} := by
  set a := pairCol j 0 with ha
  set b := pairCol j 1 with hb
  have hab : a ≠ b := by rw [ha, hb]; exact pairCol_ne j
  have ha_notS : a ∉ S := by
    intro haS
    rcases Finset.mem_insert.mp hp1 with hbc | hbc
    · rw [hbc] at hab
      exact h1 j ⟨by rw [← ha]; exact Finset.mem_insert_of_mem haS, by rw [← hb, hbc]; exact Finset.mem_insert_self _ _⟩
    · rcases Finset.mem_insert.mp hbc with hbc2 | hbcS
      · exact h2 j ⟨by rw [← ha]; exact Finset.mem_insert_of_mem haS, by rw [← hb, hbc2]; exact Finset.mem_insert_self _ _⟩
      · exact hS j ⟨haS, hbcS⟩
  have hb_notS : b ∉ S := by
    intro hbS
    rcases Finset.mem_insert.mp hp0 with hac | hac
    · rw [hac] at hab
      exact h1 j ⟨by rw [← ha, hac]; exact Finset.mem_insert_self _ _, by rw [← hb]; exact Finset.mem_insert_of_mem hbS⟩
    · rcases Finset.mem_insert.mp hac with hac2 | hacS
      · exact h2 j ⟨by rw [← ha, hac2]; exact Finset.mem_insert_self _ _, by rw [← hb]; exact Finset.mem_insert_of_mem hbS⟩
      · exact hS j ⟨hacS, hbS⟩
  have ha' : a = c1 ∨ a = c2 := by
    rcases Finset.mem_insert.mp hp0 with h | h
    · exact Or.inl h
    · rcases Finset.mem_insert.mp h with h2' | hS'
      · exact Or.inr h2'
      · exact absurd hS' ha_notS
  have hb' : b = c1 ∨ b = c2 := by
    rcases Finset.mem_insert.mp hp1 with h | h
    · exact Or.inl h
    · rcases Finset.mem_insert.mp h with h2' | hS'
      · exact Or.inr h2'
      · exact absurd hS' hb_notS
  have hc12 : c1 ≠ c2 := by
    intro he
    have haeq : a = c1 := ha'.elim id (fun h => by rw [h, he])
    have hbeq : b = c1 := hb'.elim id (fun h => by rw [h, he])
    exact hab (haeq.trans hbeq.symm)
  have hsub : ({a, b} : Finset (Fin (2*m))) ⊆ {c1, c2} := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact ha'
    · exact hb'
  have heq : ({c1, c2} : Finset (Fin (2*m))) = {a, b} := (Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_pair hab, Finset.card_pair hc12])).symm
  rw [heq, ha, hb]

end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

/-- The union of the endpoints of any edge is a pair-free row support. -/
theorem edge_union_pf (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (htrans : PairTransversal A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    {u v : Finset (Fin (2*m))} (he : (opGraph A C ρ hbin hρ).Adj u v) :
    PairFree (u ∪ v) ∧ ∃ i, i ∈ heavyRows A ∧ u ∪ v = rowSupport A i := by
  obtain ⟨_, i, hi, hp⟩ := he
  have h2 : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp hi
  have hRR : Counting.opL hbin hρ i ∪ Counting.opR hbin hρ i = rowSupport A i :=
    Counting.op_union hbin hρ h2
  -- {u,v} = {opL, opR}; taking the big union (biUnion id) of both sides
  have hbU : u ∪ v = Counting.opL hbin hρ i ∪ Counting.opR hbin hρ i := by
    have key : ({u, v} : Finset (Finset (Fin (2*m)))).biUnion id
        = ({Counting.opL hbin hρ i, Counting.opR hbin hρ i} : Finset (Finset (Fin (2*m)))).biUnion id := by
      rw [← hp, Counting.opPairF]
    simpa using key
  refine ⟨?_, i, hi, hbU.trans hRR⟩
  rw [hbU, hRR]; exact pairFree_rowSupport htrans i

end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

/-- Structural: an edge gives a heavy row whose rowSupport is the union. -/
theorem edge_row (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    {u v : Finset (Fin (2*m))} (he : (opGraph A C ρ hbin hρ).Adj u v) :
    ∃ i ∈ heavyRows A, u ∪ v = rowSupport A i := by
  obtain ⟨_, i, hi, hp⟩ := he
  refine ⟨i, hi, ?_⟩
  have h2 : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp hi
  have hbU : u ∪ v = Counting.opL hbin hρ i ∪ Counting.opR hbin hρ i := by
    have key : ({u, v} : Finset (Finset (Fin (2*m)))).biUnion id
        = ({Counting.opL hbin hρ i, Counting.opR hbin hρ i} : Finset (Finset (Fin (2*m)))).biUnion id := by
      rw [← hp, Counting.opPairF]
    simpa using key
  rw [hbU, Counting.op_union hbin hρ h2]

/-- An operand of a heavy row is a proper subset of the row support. -/
theorem operand_ssubset (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    {v : Finset (Fin (2*m))} {i : Fin n} (hi : i ∈ heavyRows A)
    (hv : v = Counting.opL hbin hρ i ∨ v = Counting.opR hbin hρ i) :
    v ⊂ rowSupport A i := by
  have h2 : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp hi
  rcases hv with rfl | rfl
  · exact Counting.opL_ssubset hbin hρ h2
  · exact Counting.opR_ssubset hbin hρ h2

end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

/-- From an edge `{v,{c}}`, `c ∉ v` (else `v` would equal a row support, contradicting properness). -/
theorem edge_col_not_mem (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    {v : Finset (Fin (2*m))} {c : Fin (2*m)}
    (hadj : (opGraph A C ρ hbin hρ).Adj v {c}) : c ∉ v := by
  intro hc
  obtain ⟨_, i, hi, hp⟩ := hadj
  have h2 : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp hi
  have hv : v = Counting.opL hbin hρ i ∨ v = Counting.opR hbin hρ i := by
    have hpair : ({Counting.opL hbin hρ i, Counting.opR hbin hρ i} : Finset (Finset (Fin (2*m)))) = {v, {c}} := by
      rw [← Counting.opPairF]; exact hp
    have hmem : v ∈ ({Counting.opL hbin hρ i, Counting.opR hbin hρ i} : Finset (Finset (Fin (2*m)))) := by
      rw [hpair]; exact Finset.mem_insert_self _ _
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem
  have hsub := operand_ssubset A C ρ hbin hρ hi hv
  -- v ∪ {c} = opL i ∪ opR i = rowSupport i, but also = v since c∈v
  have hU : v ∪ {c} = Counting.opL hbin hρ i ∪ Counting.opR hbin hρ i := by
    have key : ({v, {c}} : Finset (Finset (Fin (2*m)))).biUnion id
        = ({Counting.opL hbin hρ i, Counting.opR hbin hρ i} : Finset (Finset (Fin (2*m)))).biUnion id := by
      rw [← hp, Counting.opPairF]
    have l : ({v, {c}} : Finset (Finset (Fin (2*m)))).biUnion id = v ∪ {c} := by simp
    have r : ({Counting.opL hbin hρ i, Counting.opR hbin hρ i} : Finset (Finset (Fin (2*m)))).biUnion id
        = Counting.opL hbin hρ i ∪ Counting.opR hbin hρ i := by simp
    rw [l, r] at key; exact key
  have hveq : v ∪ {c} = v := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hc)
  rw [hveq, Counting.op_union hbin hρ h2] at hU
  -- hU : v = rowSupport i, contradicting v ⊂ rowSupport i
  exact hsub.ne hU

end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

/-- Two distinct `B0`-neighbours of a pair-free `v` share a pair (`pidx` equal). -/
theorem b0_neighbors_paired (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (htrans : PairTransversal A) (hcover : PairCovering A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    {v : Finset (Fin (2*m))} (hvpf : PairFree v) {c1 c2 : Fin (2*m)} (hc12 : c1 ≠ c2)
    (h1 : (opGraph A C ρ hbin hρ).Adj v {c1}) (h2 : (opGraph A C ρ hbin hρ).Adj v {c2}) :
    pidx c1 = pidx c2 := by
  have hn1 := edge_col_not_mem A C ρ hbin hρ h1
  have hn2 := edge_col_not_mem A C ρ hbin hρ h2
  obtain ⟨i, hi, hu1⟩ := edge_row A C ρ hbin hρ h1
  obtain ⟨j, hj, hu2⟩ := edge_row A C ρ hbin hρ h2
  -- rows i ≠ j (supports differ since c1 in row i not v, and c1 not in row j? )
  -- hu1: v ∪ {c1} = rowSupport i ; hu2: v ∪ {c2} = rowSupport j
  have h2i : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp hi
  have h2j : 2 ≤ (rowSupport A j).card := (mem_heavyRows A j).mp hj
  -- c1 ∈ row i (via hu1), c2 ∈ row j
  -- rows i,j distinct: if i=j then rowSupport i = rowSupport j, so v∪{c1}=v∪{c2},
  --   but c1∉v, c2∉v, c1≠c2 => v∪{c1}≠v∪{c2}. contradiction.
  have hij : i ≠ j := by
    intro he
    have heq : v ∪ {c1} = v ∪ {c2} := by
      rw [hu1, he, ← hu2]
    have hc1mem : c1 ∈ v ∪ {c2} := by rw [← heq]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    rw [Finset.mem_union, Finset.mem_singleton] at hc1mem
    rcases hc1mem with h | h
    · exact hn1 h
    · exact hc12 h
  -- apply PairCovering to rows i,j (distinct)
  obtain ⟨t, g0, g1⟩ := hcover i j hij
  -- the pair in row_i ∨ row_j = (v∪{c1}) ∪ (v∪{c2}) = v ∪ {c1,c2}
  have hunion : (rowSupport A i) ∪ (rowSupport A j) = v ∪ {c1} ∪ {c2} := by
    rw [← hu1, ← hu2]
    ext x; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
  -- pair {pairCol t 0, pairCol t 1} ⊆ v∪{c1,c2}
  have hp0 : pairCol t 0 ∈ insert c1 (insert c2 v) := by
    have hu : pairCol t 0 ∈ (rowSupport A i) ∪ (rowSupport A j) := by
      rcases g0 with h | h
      · exact Finset.mem_union_left _ ((mem_rowSupport A i _).mpr h)
      · exact Finset.mem_union_right _ ((mem_rowSupport A j _).mpr h)
    have hset : insert c1 (insert c2 v) = v ∪ {c1} ∪ {c2} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
    rw [hset]; rw [hunion] at hu; exact hu
  have hp1 : pairCol t 1 ∈ insert c1 (insert c2 v) := by
    have hu : pairCol t 1 ∈ (rowSupport A i) ∪ (rowSupport A j) := by
      rcases g1 with h | h
      · exact Finset.mem_union_left _ ((mem_rowSupport A i _).mpr h)
      · exact Finset.mem_union_right _ ((mem_rowSupport A j _).mpr h)
    have hset : insert c1 (insert c2 v) = v ∪ {c1} ∪ {c2} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
    rw [hset]; rw [hunion] at hu; exact hu
  -- insert c1 (insert c2 v) = v ∪ {c1,c2} = insert c1 (insert c2 v)
  -- partners_of_pair needs S=v, insert c1 v, insert c2 v pair-free, and pair in insert c1 (insert c2 v)
  have hpf1 : PairFree (insert c1 v) := by
    rw [show insert c1 v = v ∪ {c1} by ext x; simp [Finset.mem_insert, Finset.mem_union]]
    exact (edge_union_pf A C ρ htrans hbin hρ h1).1
  have hpf2 : PairFree (insert c2 v) := by
    rw [show insert c2 v = v ∪ {c2} by ext x; simp [Finset.mem_insert, Finset.mem_union]]
    exact (edge_union_pf A C ρ htrans hbin hρ h2).1
  -- reorder insert c1 (insert c2 v) to match partners_of_pair's (insert c1 (insert c2 S))
  have hp0' : pairCol t 0 ∈ insert c1 (insert c2 v) := hp0
  have hp1' : pairCol t 1 ∈ insert c1 (insert c2 v) := hp1
  have hpp := partners_of_pair hvpf hpf1 hpf2 hp0' hp1'
  -- {c1,c2} = {pairCol t 0, pairCol t 1} => pidx c1 = pidx c2
  have : pidx c1 = pidx c2 := by
    have h1mem : c1 ∈ ({pairCol t 0, pairCol t 1} : Finset (Fin (2*m))) := by rw [← hpp]; exact Finset.mem_insert_self _ _
    have h2mem : c2 ∈ ({pairCol t 0, pairCol t 1} : Finset (Fin (2*m))) := by rw [← hpp]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
    rw [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
    rcases h1mem with rfl | rfl <;> rcases h2mem with rfl | rfl
    · rfl
    · rw [pidx_pairCol, pidx_pairCol]
    · rw [pidx_pairCol, pidx_pairCol]
    · rfl
  exact this

end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

/-- **Degree bound into `B0`.** A pair-free `v` has ≤ 2 `B0`-neighbours. -/
theorem b0_degree_le_two (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (htrans : PairTransversal A) (hcover : PairCovering A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    {v : Finset (Fin (2*m))} (hvpf : PairFree v) :
    ((Counting.B0 hbin hρ).filter (fun S => (opGraph A C ρ hbin hρ).Adj v S)).card ≤ 2 := by
  classical
  let T := (Counting.B0 hbin hρ).filter (fun S => (opGraph A C ρ hbin hρ).Adj v S)
  change T.card ≤ 2
  rcases Finset.eq_empty_or_nonempty T with h0 | ⟨e0, he0⟩
  · rw [h0]; simp
  -- T nonempty => Fin (2m) nonempty => m >= 1
  haveI : Nonempty (Fin (2*m)) := by
    obtain ⟨c, -⟩ := Finset.card_eq_one.mp ((Finset.mem_filter.mp (Finset.mem_filter.mp he0).1).2)
    exact ⟨c⟩
  set col : Finset (Fin (2*m)) → Fin (2*m) := fun S =>
    if hS : S ∈ T then (Finset.card_eq_one.mp ((Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2)).choose
    else Classical.arbitrary _ with hcoldef
  have hcolspec : ∀ S ∈ T, S = {col S} := by
    intro S hS
    simp only [hcoldef]
    rw [dif_pos hS]
    exact (Finset.card_eq_one.mp ((Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2)).choose_spec
  -- base column c0 = col e0
  -- Show all columns col S lie in pcols (pidx c0) and the map is injective.
  have hmem : ∀ S ∈ T, col S ∈ pcols (pidx (col e0)) := by
    intro S hS
    have hadjS : (opGraph A C ρ hbin hρ).Adj v S := (Finset.mem_filter.mp hS).2
    have hadj0 : (opGraph A C ρ hbin hρ).Adj v e0 := (Finset.mem_filter.mp he0).2
    by_cases hSe : S = e0
    · rw [hSe]; exact mem_pcols_pidx _
    · have hcolS : S = {col S} := hcolspec S hS
      have hcol0 : e0 = {col e0} := hcolspec e0 he0
      have hcc : col S ≠ col e0 := by
        intro he; apply hSe; rw [hcolS, hcol0, he]
      -- edges v-{colS} and v-{col0}, distinct columns
      have hadjS' : (opGraph A C ρ hbin hρ).Adj v {col S} := by rw [← hcolS]; exact hadjS
      have hadj0' : (opGraph A C ρ hbin hρ).Adj v {col e0} := by rw [← hcol0]; exact hadj0
      have hp := b0_neighbors_paired A C ρ htrans hcover hbin hρ hvpf hcc hadjS' hadj0'
      rw [mem_pcols]
      rcases mem_pcols _ _ |>.mp (mem_pcols_pidx (col S)) with h | h
      · left; rw [h, hp]
      · right; rw [h, hp]
  have hinj : Set.InjOn col ↑T := by
    intro S hS S' hS' heq
    rw [hcolspec S (by simpa using hS), hcolspec S' (by simpa using hS'), heq]
  have hle := Finset.card_le_card_of_injOn col (by
    intro S hS; exact hmem S (by simpa using hS)) hinj
  calc T.card ≤ (pcols (pidx (col e0))).card := hle
    _ = 2 := pcols_card _

end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

/-- `B1`-vertices are pair-free (subsets of pair-free row supports / are operands). -/
theorem b1_pairfree (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (htrans : PairTransversal A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    {v : Finset (Fin (2*m))} (hv : v ∈ Counting.B1 hbin hρ) : PairFree v := by
  classical
  rw [Counting.B1, Finset.mem_filter, Counting.operandSupports, Finset.mem_biUnion] at hv
  obtain ⟨⟨i, _, hvi⟩, _⟩ := hv
  have h2 : 2 ≤ (rowSupport A i).card := by
    by_contra hc; rw [dite_eq_right hc] at hvi; simp at hvi
  rw [dite_eq_left h2] at hvi
  rw [Finset.mem_insert, Finset.mem_singleton] at hvi
  rcases hvi with hvi | hvi
  · rw [show v = Counting.opL hbin hρ i by rw [hvi, Counting.opL_eq hbin hρ h2]]
    exact opL_pairFree A C ρ htrans hbin hρ
  · rw [show v = Counting.opR hbin hρ i by rw [hvi, Counting.opR_eq hbin hρ h2]]
    exact opR_pairFree A C ρ htrans hbin hρ

end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

/-- Any operand support is pair-free. -/
theorem operand_pairfree (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (htrans : PairTransversal A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    {v : Finset (Fin (2*m))} (hv : v ∈ Counting.operandSupports hbin hρ) : PairFree v := by
  classical
  rw [Counting.operandSupports, Finset.mem_biUnion] at hv
  obtain ⟨i, _, hvi⟩ := hv
  by_cases h2 : 2 ≤ (rowSupport A i).card
  · rw [dite_eq_left h2] at hvi
    rw [Finset.mem_insert, Finset.mem_singleton] at hvi
    rcases hvi with hvi | hvi
    · rw [show v = Counting.opL hbin hρ i by rw [hvi, Counting.opL_eq hbin hρ h2]]
      exact opL_pairFree A C ρ htrans hbin hρ
    · rw [show v = Counting.opR hbin hρ i by rw [hvi, Counting.opR_eq hbin hρ h2]]
      exact opR_pairFree A C ρ htrans hbin hρ
  · rw [dite_eq_right h2] at hvi; simp at hvi

/-- The `B1`-induced subgraph of `opGraph` is triangle-free. -/
theorem b1_cliqueFree (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (htrans : PairTransversal A) (hcover : PairCovering A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    (opGraph A C ρ hbin hρ).CliqueFreeOn (↑(Counting.B1 hbin hρ)) 3 := by
  classical
  intro t ht hclique
  rw [SimpleGraph.isNClique_iff] at hclique
  obtain ⟨hcl, hcard⟩ := hclique
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
  have ht' : ∀ x ∈ ({u,v,w} : Finset (Finset (Fin (2*m)))), x ∈ Counting.B1 hbin hρ := by
    intro x hx; exact ht hx
  have hupf := b1_pairfree A C ρ htrans hbin hρ (ht' u (by simp))
  have hvpf := b1_pairfree A C ρ htrans hbin hρ (ht' v (by simp))
  have hwpf := b1_pairfree A C ρ htrans hbin hρ (ht' w (by simp))
  have huv' : (opGraph A C ρ hbin hρ).Adj u v := hcl (by simp) (by simp) huv
  have huw' : (opGraph A C ρ hbin hρ).Adj u w := hcl (by simp) (by simp) huw
  have hvw' : (opGraph A C ρ hbin hρ).Adj v w := hcl (by simp) (by simp) hvw
  have huvpf : PairFree (u ∪ v) := (edge_union_pf A C ρ htrans hbin hρ huv').1
  have huwpf : PairFree (u ∪ w) := (edge_union_pf A C ρ htrans hbin hρ huw').1
  have hvwpf : PairFree (v ∪ w) := (edge_union_pf A C ρ htrans hbin hρ hvw').1
  -- a pair lies in u∪v∪w : take two edges, if their rows differ
  obtain ⟨i, hi, hui⟩ := edge_row A C ρ hbin hρ huv'
  obtain ⟨j, hj, huj⟩ := edge_row A C ρ hbin hρ huw'
  -- Extract, for each of the 3 edges, the heavy row that realises it (with its union).
  have edge_data : ∀ (a b : Finset (Fin (2*m))), (opGraph A C ρ hbin hρ).Adj a b →
      ∃ i, i ∈ heavyRows A ∧ Counting.opPairF hbin hρ i = {a, b} ∧ a ∪ b = rowSupport A i := by
    intro a b hab
    obtain ⟨_, i, hi, hp⟩ := hab
    refine ⟨i, hi, hp, ?_⟩
    have h2 : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp hi
    have hbU : a ∪ b = Counting.opL hbin hρ i ∪ Counting.opR hbin hρ i := by
      have key : ({a, b} : Finset (Finset (Fin (2*m)))).biUnion id
          = ({Counting.opL hbin hρ i, Counting.opR hbin hρ i} : Finset (Finset (Fin (2*m)))).biUnion id := by
        rw [← hp, Counting.opPairF]
      simpa using key
    rw [hbU, Counting.op_union hbin hρ h2]
  obtain ⟨i, hi, hpuv, hUi⟩ := edge_data u v huv'
  obtain ⟨j, hj, hpuw, hUj⟩ := edge_data u w huw'
  obtain ⟨k, hk, hpvw, hUk⟩ := edge_data v w hvw'
  have hpair_in : ∃ jj : Fin m, pairCol jj 0 ∈ u ∪ v ∪ w ∧ pairCol jj 1 ∈ u ∪ v ∪ w := by
    -- use two of the three edge-rows that differ; the union of their supports ⊆ u∪v∪w.
    -- helper: a pair covered by rowSupport i ∪ rowSupport k lies in u∪v∪w if both ⊆ u∪v∪w
    have subi : rowSupport A i ⊆ u ∪ v ∪ w := by
      rw [← hUi]; intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
    have subk : rowSupport A k ⊆ u ∪ v ∪ w := by
      rw [← hUk]; intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
    have subj : rowSupport A j ⊆ u ∪ v ∪ w := by
      rw [← hUj]; intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
    -- case split on two distinct rows
    by_cases hik : i = k
    · by_cases hij : i = j
      · -- all equal: opPairF i = {u,v} = {u,w}, contradiction v=w
        have hseteq : ({u, v} : Finset (Finset (Fin (2*m)))) = {u, w} := by
          rw [← hpuv, hij, hpuw]
        have hvw_eq : v = w := by
          have : v ∈ ({u, w} : Finset (Finset (Fin (2*m)))) := by rw [← hseteq]; simp
          rw [Finset.mem_insert, Finset.mem_singleton] at this
          exact this.elim (fun h => absurd h.symm huv) id
        exact absurd hvw_eq hvw
      · -- i = k, i ≠ j: use rows i, j
        obtain ⟨jj, g0, g1⟩ := hcover i j hij
        refine ⟨jj, ?_, ?_⟩
        · rcases g0 with h | h
          · exact subi ((mem_rowSupport A i _).mpr h)
          · exact subj ((mem_rowSupport A j _).mpr h)
        · rcases g1 with h | h
          · exact subi ((mem_rowSupport A i _).mpr h)
          · exact subj ((mem_rowSupport A j _).mpr h)
    · -- i ≠ k: use rows i, k
      obtain ⟨jj, g0, g1⟩ := hcover i k hik
      refine ⟨jj, ?_, ?_⟩
      · rcases g0 with h | h
        · exact subi ((mem_rowSupport A i _).mpr h)
        · exact subk ((mem_rowSupport A k _).mpr h)
      · rcases g1 with h | h
        · exact subi ((mem_rowSupport A i _).mpr h)
        · exact subk ((mem_rowSupport A k _).mpr h)
  obtain ⟨jj, hp0, hp1⟩ := hpair_in
  exact three_pairfree_contra hupf hvpf hwpf huvpf huwpf hvwpf hp0 hp1

/-- The subgraph of `opGraph` restricted to operand supports is triangle-free. -/
theorem operand_cliqueFree (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (htrans : PairTransversal A) (hcover : PairCovering A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    (opGraph A C ρ hbin hρ).CliqueFreeOn (↑(Counting.operandSupports hbin hρ)) 3 := by
  classical
  intro t ht hclique
  rw [SimpleGraph.isNClique_iff] at hclique
  obtain ⟨hcl, hcard⟩ := hclique
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
  have ht' : ∀ x ∈ ({u,v,w} : Finset (Finset (Fin (2*m)))), x ∈ Counting.operandSupports hbin hρ := by
    intro x hx; exact ht hx
  have hupf := operand_pairfree A C ρ htrans hbin hρ (ht' u (by simp))
  have hvpf := operand_pairfree A C ρ htrans hbin hρ (ht' v (by simp))
  have hwpf := operand_pairfree A C ρ htrans hbin hρ (ht' w (by simp))
  have huv' : (opGraph A C ρ hbin hρ).Adj u v := hcl (by simp) (by simp) huv
  have huw' : (opGraph A C ρ hbin hρ).Adj u w := hcl (by simp) (by simp) huw
  have hvw' : (opGraph A C ρ hbin hρ).Adj v w := hcl (by simp) (by simp) hvw
  have huvpf : PairFree (u ∪ v) := (edge_union_pf A C ρ htrans hbin hρ huv').1
  have huwpf : PairFree (u ∪ w) := (edge_union_pf A C ρ htrans hbin hρ huw').1
  have hvwpf : PairFree (v ∪ w) := (edge_union_pf A C ρ htrans hbin hρ hvw').1
  -- a pair lies in u∪v∪w : take two edges, if their rows differ
  obtain ⟨i, hi, hui⟩ := edge_row A C ρ hbin hρ huv'
  obtain ⟨j, hj, huj⟩ := edge_row A C ρ hbin hρ huw'
  -- Extract, for each of the 3 edges, the heavy row that realises it (with its union).
  have edge_data : ∀ (a b : Finset (Fin (2*m))), (opGraph A C ρ hbin hρ).Adj a b →
      ∃ i, i ∈ heavyRows A ∧ Counting.opPairF hbin hρ i = {a, b} ∧ a ∪ b = rowSupport A i := by
    intro a b hab
    obtain ⟨_, i, hi, hp⟩ := hab
    refine ⟨i, hi, hp, ?_⟩
    have h2 : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp hi
    have hbU : a ∪ b = Counting.opL hbin hρ i ∪ Counting.opR hbin hρ i := by
      have key : ({a, b} : Finset (Finset (Fin (2*m)))).biUnion id
          = ({Counting.opL hbin hρ i, Counting.opR hbin hρ i} : Finset (Finset (Fin (2*m)))).biUnion id := by
        rw [← hp, Counting.opPairF]
      simpa using key
    rw [hbU, Counting.op_union hbin hρ h2]
  obtain ⟨i, hi, hpuv, hUi⟩ := edge_data u v huv'
  obtain ⟨j, hj, hpuw, hUj⟩ := edge_data u w huw'
  obtain ⟨k, hk, hpvw, hUk⟩ := edge_data v w hvw'
  have hpair_in : ∃ jj : Fin m, pairCol jj 0 ∈ u ∪ v ∪ w ∧ pairCol jj 1 ∈ u ∪ v ∪ w := by
    -- use two of the three edge-rows that differ; the union of their supports ⊆ u∪v∪w.
    -- helper: a pair covered by rowSupport i ∪ rowSupport k lies in u∪v∪w if both ⊆ u∪v∪w
    have subi : rowSupport A i ⊆ u ∪ v ∪ w := by
      rw [← hUi]; intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
    have subk : rowSupport A k ⊆ u ∪ v ∪ w := by
      rw [← hUk]; intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
    have subj : rowSupport A j ⊆ u ∪ v ∪ w := by
      rw [← hUj]; intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
    -- case split on two distinct rows
    by_cases hik : i = k
    · by_cases hij : i = j
      · -- all equal: opPairF i = {u,v} = {u,w}, contradiction v=w
        have hseteq : ({u, v} : Finset (Finset (Fin (2*m)))) = {u, w} := by
          rw [← hpuv, hij, hpuw]
        have hvw_eq : v = w := by
          have : v ∈ ({u, w} : Finset (Finset (Fin (2*m)))) := by rw [← hseteq]; simp
          rw [Finset.mem_insert, Finset.mem_singleton] at this
          exact this.elim (fun h => absurd h.symm huv) id
        exact absurd hvw_eq hvw
      · -- i = k, i ≠ j: use rows i, j
        obtain ⟨jj, g0, g1⟩ := hcover i j hij
        refine ⟨jj, ?_, ?_⟩
        · rcases g0 with h | h
          · exact subi ((mem_rowSupport A i _).mpr h)
          · exact subj ((mem_rowSupport A j _).mpr h)
        · rcases g1 with h | h
          · exact subi ((mem_rowSupport A i _).mpr h)
          · exact subj ((mem_rowSupport A j _).mpr h)
    · -- i ≠ k: use rows i, k
      obtain ⟨jj, g0, g1⟩ := hcover i k hik
      refine ⟨jj, ?_, ?_⟩
      · rcases g0 with h | h
        · exact subi ((mem_rowSupport A i _).mpr h)
        · exact subk ((mem_rowSupport A k _).mpr h)
      · rcases g1 with h | h
        · exact subi ((mem_rowSupport A i _).mpr h)
        · exact subk ((mem_rowSupport A k _).mpr h)
  obtain ⟨jj, hp0, hp1⟩ := hpair_in
  exact three_pairfree_contra hupf hvpf hwpf huvpf huwpf hvwpf hp0 hp1


end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

-- The subtype graph on operand supports
noncomputable def subGraph (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    SimpleGraph ↥(Counting.operandSupports hbin hρ) where
  Adj u v := (opGraph A C ρ hbin hρ).Adj u.1 v.1
  symm := ⟨fun u v h => (opGraph A C ρ hbin hρ).symm.symm u.1 v.1 h⟩
  loopless := ⟨fun u h => (opGraph A C ρ hbin hρ).loopless.irrefl u.1 h⟩

noncomputable instance subGraph_decidableRel (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) : DecidableRel (subGraph A C ρ hbin hρ).Adj :=
  fun u v => opGraph_decidableRel A C ρ hbin hρ u.1 v.1

end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

/-- The `B0` of the operand supports, as a Finset of the subtype vertices. -/
noncomputable def B0sub (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    Finset ↥(Counting.operandSupports hbin hρ) :=
  Finset.univ.filter (fun S => S.1 ∈ Counting.B0 hbin hρ)

/-- Each heavy row gives a distinct edge of `subGraph`. -/
theorem heavy_edges (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (hinc : RowsIncomparable A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    (heavyRows A).card ≤ (subGraph A C ρ hbin hρ).edgeFinset.card := by
  classical
  rcases Finset.eq_empty_or_nonempty (heavyRows A) with hem | ⟨i0, hi0⟩
  · rw [hem]; simp
  haveI : Nonempty ↥(Counting.operandSupports hbin hρ) :=
    ⟨⟨_, Counting.opL_mem_operandSupports hbin hρ ((mem_heavyRows A i0).mp hi0)⟩⟩
  -- map each heavy row i to the edge {opL i, opR i}, as an edge of subGraph.
  -- opL i, opR i ∈ operandSupports (as subtype vertices)
  set f : Fin n → Sym2 ↥(Counting.operandSupports hbin hρ) := fun i =>
    if hi : i ∈ heavyRows A then
      s(⟨Counting.opL hbin hρ i, Counting.opL_mem_operandSupports hbin hρ ((mem_heavyRows A i).mp hi)⟩,
        ⟨Counting.opR hbin hρ i, Counting.opR_mem_operandSupports hbin hρ ((mem_heavyRows A i).mp hi)⟩)
    else s(Classical.arbitrary _, Classical.arbitrary _) with hf
  -- f maps heavyRows into edges of subGraph, injectively
  have hmap : ∀ i ∈ heavyRows A, f i ∈ (subGraph A C ρ hbin hρ).edgeFinset := by
    intro i hi
    simp only [hf]
    rw [dif_pos hi]
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    -- the edge {opL,opR} is an adjacency in subGraph
    have h2 : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp hi
    have hadj : (opGraph A C ρ hbin hρ).Adj (Counting.opL hbin hρ i) (Counting.opR hbin hρ i) :=
      ⟨Counting.op_ne hbin hρ h2, i, hi, rfl⟩
    show (subGraph A C ρ hbin hρ).Adj ⟨Counting.opL hbin hρ i, Counting.opL_mem_operandSupports hbin hρ h2⟩
      ⟨Counting.opR hbin hρ i, Counting.opR_mem_operandSupports hbin hρ h2⟩
    exact hadj
  have hinj : Set.InjOn f ↑(heavyRows A) := by
    intro i hi j hj heq
    have hi' : i ∈ heavyRows A := hi
    have hj' : j ∈ heavyRows A := hj
    simp only [hf] at heq
    rw [dif_pos hi', dif_pos hj'] at heq
    -- s(opL i, opR i) = s(opL j, opR j) as Sym2 of subtypes; extract via opPairF_injOn
    -- The underlying sets: {opL i, opR i} = {opL j, opR j}
    have : Counting.opPairF hbin hρ i = Counting.opPairF hbin hρ j := by
      rw [Counting.opPairF, Counting.opPairF]
      -- from Sym2 equality of subtypes, the underlying Finsets equal
      have h1 := congrArg (fun e : Sym2 ↥(Counting.operandSupports hbin hρ) => e.toFinset.image Subtype.val) heq
      simp only [Sym2.toFinset_mk_eq, Finset.image_insert, Finset.image_singleton] at h1
      rw [← h1]
    exact Counting.opPairF_injOn hinc hbin hρ hi' hj' this
  exact Finset.card_le_card_of_injOn f hmap hinj

end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

/-- `B0sub` cardinality = `(B0).card`. -/
theorem B0sub_card (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    (B0sub A C ρ hbin hρ).card = (Counting.B0 hbin hρ).card := by
  classical
  unfold B0sub
  refine Finset.card_bij (fun S _ => S.1) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact hS
  · intro a _ b _ h
    exact Subtype.ext h
  · intro S hS
    simp only [Counting.B0, Finset.mem_filter] at hS
    refine ⟨⟨S, hS.1⟩, ?_, rfl⟩
    simp only [B0sub, Finset.mem_filter, Finset.mem_univ, true_and, Counting.B0, Finset.mem_filter]
    exact hS

end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

theorem subGraph_eq_induce (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    subGraph A C ρ hbin hρ = (opGraph A C ρ hbin hρ).induce (↑(Counting.operandSupports hbin hρ)) := by
  ext u v
  rfl

theorem subGraph_cliqueFree (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (htrans : PairTransversal A) (hcover : PairCovering A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    (subGraph A C ρ hbin hρ).CliqueFree 3 := by
  rw [subGraph_eq_induce A C ρ hbin hρ, SimpleGraph.cliqueFree_induce_iff]
  exact operand_cliqueFree A C ρ htrans hcover hbin hρ

end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

theorem subGraph_deg (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (htrans : PairTransversal A) (hcover : PairCovering A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    (v : ↥(Counting.operandSupports hbin hρ)) :
    ((subGraph A C ρ hbin hρ).neighborFinset v ∩ B0sub A C ρ hbin hρ).card ≤ 2 := by
  classical
  -- Map each neighbor S to S.1; injective; image ⊆ B0.filter (Adj v.1) which has card ≤ 2.
  have hb := b0_degree_le_two A C ρ htrans hcover hbin hρ (operand_pairfree A C ρ htrans hbin hρ v.2)
  have hinj : Set.InjOn (fun S : ↥(Counting.operandSupports hbin hρ) => S.1)
      ↑((subGraph A C ρ hbin hρ).neighborFinset v ∩ B0sub A C ρ hbin hρ) := by
    intro a _ b _ h; exact Subtype.ext h
  have hmap : ∀ S ∈ ((subGraph A C ρ hbin hρ).neighborFinset v ∩ B0sub A C ρ hbin hρ),
      S.1 ∈ (Counting.B0 hbin hρ).filter (fun S => (opGraph A C ρ hbin hρ).Adj v.1 S) := by
    intro S hS
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hS
    obtain ⟨hadj, hb0sub⟩ := hS
    simp only [B0sub, Finset.mem_filter, Finset.mem_univ, true_and] at hb0sub
    exact Finset.mem_filter.mpr ⟨hb0sub, hadj⟩
  have hcard := Finset.card_le_card_of_injOn (fun S : ↥(Counting.operandSupports hbin hρ) => S.1)
    (fun a ha => hmap a (by simpa using ha)) hinj
  exact le_trans hcard hb

end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

/-- `B1 ⊆ operandSupports`, so `#operandSupports = #B0 + #B1`. -/
theorem card_verts (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    (Fintype.card ↥(Counting.operandSupports hbin hρ)) - (B0sub A C ρ hbin hρ).card
      = (Counting.B1 hbin hρ).card := by
  classical
  rw [Fintype.card_coe, B0sub_card, ← Counting.B0_B1_card hbin hρ]
  -- operandSupports.card - B0.card = B1.card
  have := Counting.B0_B1_card hbin hρ
  omega

/-- The main graph bound applied. -/
theorem graph_bound_applied (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (htrans : PairTransversal A) (hcover : PairCovering A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    (heavyRows A).card ≤ (Counting.B1 hbin hρ).card ^ 2 / 4 + 2 * (Counting.B1 hbin hρ).card
      + (Counting.B0 hbin hρ).card := by
  classical
  have hgb := graph_edge_bound (subGraph A C ρ hbin hρ) (B0sub A C ρ hbin hρ)
    (subGraph_cliqueFree A C ρ htrans hcover hbin hρ)
    (fun v => subGraph_deg A C ρ htrans hcover hbin hρ v)
  -- rewrite RHS via card_verts and B0sub_card
  rw [card_verts A C ρ hbin hρ, B0sub_card A C ρ hbin hρ] at hgb
  exact le_trans (heavy_edges A C ρ (rows_incomparable htrans hcover) hbin hρ) hgb

end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

theorem heavy_ge (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (htrans : PairTransversal A) (hcover : PairCovering A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    (hn : 3 ≤ n) :
    n - 1 ≤ (heavyRows A).card := by
  have hnz : ∀ i, rowSupport A i ≠ ∅ := no_zero_rows (by omega) htrans hcover
  have hHL := heavy_add_light (A := A) hnz
  have hL := at_most_one_light hn htrans hcover
  omega

/-- `B0.card ≤ 2m`. -/
theorem B0_card_le_2m (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (htrans : PairTransversal A) (hcover : PairCovering A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    (Counting.B0 hbin hρ).card ≤ 2*m := by
  have hinc := rows_incomparable htrans hcover
  have h := Counting.B0_card_le (A := A) hinc hbin hρ
  -- B0.card ≤ 2m - lightRows.card ≤ 2m
  omega

end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

/-- Numeric: if `n-1 <= B^2/4 + 2B + 2m` then `2 sqrt(n-2m+3) - 4 <= B`. -/
theorem sqrt_bound (B : ℕ) (h : n - 1 ≤ B ^ 2 / 4 + 2 * B + m * 2) (hn2m : 2*m ≤ n) :
    2 * Real.sqrt ((n - 2*m + 3 : ℕ) : ℝ) - 4 ≤ (B : ℝ) := by
  -- Key: 4(n-2m+3) ≤ (B+4)^2
  have hsqR : (4:ℝ) * ((n - 2*m + 3 : ℕ) : ℝ) ≤ ((B:ℝ)+4)^2 := by
    rcases Nat.eq_zero_or_pos (n - 2*m) with h0 | hpos
    · -- n - 2m = 0: n-2m+3 = 3, need 12 ≤ (B+4)^2, true since B+4 ≥ 4
      have : (n - 2*m + 3 : ℕ) = 3 := by omega
      rw [this]; push_cast
      nlinarith [(Nat.cast_nonneg B : (0:ℝ) ≤ B)]
    · -- n - 2m ≥ 1
      have key : n - 1 ≤ B^2/4 + 2*B + m*2 := h
      have h4 : 4*(n-1) ≤ B^2 + 8*B + 8*m := by
        have hd : B^2/4 * 4 ≤ B^2 := Nat.div_mul_le_self _ _
        have e : 4*(B^2/4 + 2*B + m*2) = 4*(B^2/4) + 8*B + 8*m := by ring
        have hh : 4*(n-1) ≤ 4*(B^2/4 + 2*B + m*2) := by omega
        omega
      have hN : ((n - 2*m + 3 : ℕ) : ℝ) = (n:ℝ) - 2*(m:ℝ) + 3 := by
        have h2m : 2*m ≤ n := by omega
        rw [show (n - 2*m + 3 : ℕ) = (n - 2*m) + 3 from by omega]
        rw [Nat.cast_add, Nat.cast_sub h2m, Nat.cast_mul]
        push_cast; ring
      rw [hN]
      have h4R : 4*((n:ℝ) - 1) ≤ (B:ℝ)^2 + 8*(B:ℝ) + 8*(m:ℝ) := by
        have hcast : ((4*(n-1) : ℕ):ℝ) ≤ ((B^2 + 8*B + 8*m : ℕ):ℝ) := by exact_mod_cast h4
        push_cast at hcast
        rw [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
        push_cast at hcast; linarith
      nlinarith [h4R]
  have hnn : (0:ℝ) ≤ (n - 2*m + 3 : ℕ) := by positivity
  have hsqr : 2 * Real.sqrt ((n-2*m+3 : ℕ):ℝ) ≤ (B:ℝ) + 4 := by
    have e1 : 2 * Real.sqrt ((n-2*m+3 : ℕ):ℝ) = Real.sqrt (4 * ((n-2*m+3 : ℕ):ℝ)) := by
      rw [show (4:ℝ) * ((n-2*m+3:ℕ):ℝ) = 2^2 * ((n-2*m+3:ℕ):ℝ) from by norm_num]
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2^2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    rw [e1]
    calc Real.sqrt (4 * ((n-2*m+3 : ℕ):ℝ)) ≤ Real.sqrt (((B:ℝ)+4)^2) := Real.sqrt_le_sqrt hsqR
      _ = (B:ℝ) + 4 := Real.sqrt_sq (by positivity)
  linarith

end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

/-- **Lemma 3 (binary form).** For a binary `{∨}`-circuit `C` computing `A` (size `n × 2m`, `n > 2m`)
satisfying the pair conditions,
`n + 2√(n-2m+3) - 5 ≤ complexity C`. -/
theorem lemma3_binary (A : BMat n (2*m)) (C : Circuit (2*m)) (ρ : Fin n → Fin C.N)
    (htrans : PairTransversal A) (hcover : PairCovering A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    (hn : 3 ≤ n) (hnm : 2*m < n) :
    (n : ℝ) + 2 * Real.sqrt ((n - 2*m + 3 : ℕ) : ℝ) - 5 ≤ (C.complexity : ℝ) := by
  have hinc := rows_incomparable htrans hcover
  -- heavy ≤ B1^2/4 + 2B1 + B0 ≤ B1^2/4 + 2B1 + 2m
  have hgb := graph_bound_applied A C ρ htrans hcover hbin hρ
  have hB0 := B0_card_le_2m A C ρ htrans hcover hbin hρ
  have hheavy := heavy_ge A C ρ htrans hcover hbin hρ hn
  -- so n-1 ≤ B1^2/4 + 2B1 + 2m
  have hkey : n - 1 ≤ (Counting.B1 hbin hρ).card ^ 2 / 4 + 2 * (Counting.B1 hbin hρ).card + m * 2 := by
    omega
  have hsqrt := sqrt_bound (Counting.B1 hbin hρ).card hkey (by omega)
  -- complexity ≥ heavy + B1 ≥ (n-1) + B1
  have hgate := Counting.heavy_add_B1_le_gates hinc hbin hρ
  -- combine real inequality
  have hgateR : ((heavyRows A).card : ℝ) + ((Counting.B1 hbin hρ).card : ℝ) ≤ (C.complexity : ℝ) := by
    exact_mod_cast hgate
  have hheavyR : (n : ℝ) - 1 ≤ ((heavyRows A).card : ℝ) := by
    have : ((n - 1 : ℕ) : ℝ) ≤ ((heavyRows A).card : ℝ) := by exact_mod_cast hheavy
    rwa [Nat.cast_sub (by omega : 1 ≤ n)] at this
  linarith

end L3
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
namespace L3
open MatrixFacts
variable {n m : ℕ}

/-- **Lemma 3 (linear `{∨}`-complexity form), unconditional.** -/
theorem lemma3 (A : BMat n (2*m)) (htrans : PairTransversal A) (hcover : PairCovering A)
    (hcol : ∀ j : Fin (2*m), ∃ i : Fin n, A i j = true)
    (hn : 3 ≤ n) (hnm : 2*m < n) :
    (n : ℝ) + 2 * Real.sqrt ((n - 2*m + 3 : ℕ) : ℝ) - 5 ≤ (linComplexity A : ℝ) := by
  classical
  have hinc := rows_incomparable htrans hcover
  -- nonempty set of circuits
  have hrow : ∀ i : Fin n, ∃ j, A i j = true := by
    intro i
    have hne := MatrixFacts.no_zero_row hinc (by omega : 1 < n) i
    obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hne
    rw [mem_rowSupport] at hj; exact ⟨j, hj⟩
  have hne : { k | ∃ C : Circuit (2*m), C.equivComplexity = k ∧ Computes C A }.Nonempty :=
    ⟨_, Circuit.star A hrow, rfl, Circuit.star_computes A hrow⟩
  obtain ⟨C, hCeq, hCcomp⟩ := Nat.sInf_mem hne
  have hbinc : Computes C.binar A := binar_computes C A hCcomp
  have hbinb := lemma3_binary A C.binar (exists_repr_of_computes C.binar A hbinc).choose
    htrans hcover (binar_isBinary C) (exists_repr_of_computes C.binar A hbinc).choose_spec hn hnm
  rw [binar_complexity] at hbinb
  rw [hCeq] at hbinb
  exact hbinb

end L3
end Circuit
end Lin
end ThreshMon

/-! ## Section 4: Theorem 3, the depth-3 lower bound `C₃(T_n²) ≥ 2n + 2√(n+11) − 10`

The proof builds the live-AND argument matrix `Aᵀ = amatT` (shape `n × 2L'`, `L'` the number of
*live* AND gates, i.e. AND gates that reach the output through OR gates) of a depth-3 circuit.  For a
depth-3 circuit every live AND-gate argument is a depth-0 OR-sum of variables
(`liveAnd_args_orSum`), and we prove Sergeev's Lemma-3 conditions on `amatT`:

* `amatT_pairTransversal`: no variable lies in both arguments of a live AND gate (that would make the
  output true at a weight-1 input — `Extract.both_args_gate_not_orleaf`);
* `amatT_pairCovering`: distinct variables `j ≠ j'` are separated into the two arguments of some
  live AND gate (`Extract.live_sep_of_arg_mem`), so a pair is covered on both columns;
* `amatT_no_zero_col`: every argument is a nonempty OR-sum (the paper's irredundant normal form).

`theorem3_core` then combines Lemma 3 (on `amatT`, i.e. transposed `A`) with Wegener's `2n − 4`
OR-gate bound (`Yao.horBound_cslib`) via the arithmetic `arith_combine`, concluding the bound.

The gate-count input `hcost : C⁺(amatT) + (n−1) ≤ size` (the paper's `C⁺(A) + 2L' − 1 ≤ size`) is
discharged unconditionally in `hcost_holds`, from the paper's exact accounting:
* `linComplexity_amatTT_le`: the first-layer `∨`-subcircuit `B` computes the live-slot matrix, so
  `C⁺(Aᵀ) ≤ #OR-gates`;
* `andLeafSet_card_le` (the third-layer count): in the output OR-cone, the number of AND-leaves is
  at most `#cone-OR-gates + 1`.  This is the `L' − 1` third-layer OR tree.  The proof is a
  slot injection `AND-leaves ⊔ (cone-ORs ∖ {root}) ↪ cone-ORs × Fin 2`;
* `gate_partition`: `#orGates + #cone-ORs + #AND ≤ size` (the three classes are disjoint);
* the transposition principle converts `C⁺(Aᵀ) + 2L' − 1` into `C⁺(amatT) + (n−1)`.

The final `theorem3` is thus **unconditional**: any depth-3 `{∧,∨}`-circuit computing `T_n²`
(`n ≥ 3`) has size `≥ 2n + 2√(n+11) − 10`. -/

namespace ThreshMon
namespace T3
open Cslib.Circuits
open Extract
variable {n : ℕ}
/-! ### Arithmetic -/
theorem arith_sqrt_step (n L : ℕ) (hn : 3 ≤ n) (h2L : 2*L < n) :
    2*(n:ℝ) + 2*Real.sqrt ((n+11:ℕ):ℝ) - 10
      ≤ max (2*(n:ℝ) - 4 + (L:ℝ))
            (2*(n:ℝ) + 2*Real.sqrt ((n - 2*L + 3 : ℕ):ℝ) - 6) := by
  set S : ℝ := Real.sqrt ((n+11:ℕ):ℝ) with hS
  have hS2 : S^2 = (n:ℝ) + 11 := by rw [hS, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hcast : ((n - 2*L + 3 : ℕ):ℝ) = (n:ℝ) - 2*(L:ℝ) + 3 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : 2*L ≤ n)]; push_cast; ring
  by_cases hcase : 2*S ≤ (L:ℝ) + 6
  · have : 2*(n:ℝ) + 2*S - 10 ≤ 2*(n:ℝ) - 4 + (L:ℝ) := by linarith
    exact le_trans this (le_max_left _ _)
  · push Not at hcase
    have key : S - 2 ≤ Real.sqrt ((n - 2*L + 3 : ℕ):ℝ) := by
      have hnn : (0:ℝ) ≤ S - 2 := by
        rw [hS]; have : (2:ℝ) ≤ Real.sqrt ((n+11:ℕ):ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; push_cast; nlinarith
        linarith
      have hgeom : (S - 2)^2 ≤ ((n - 2*L + 3 : ℕ):ℝ) := by
        have e : (S-2)^2 = (n:ℝ) + 11 - 4*S + 4 := by nlinarith [hS2]
        rw [e, hcast]; nlinarith [hcase]
      calc S - 2 = Real.sqrt ((S-2)^2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt ((n - 2*L + 3 : ℕ):ℝ) := Real.sqrt_le_sqrt hgeom
    have : 2*(n:ℝ) + 2*S - 10 ≤ 2*(n:ℝ) + 2*Real.sqrt ((n - 2*L + 3 : ℕ):ℝ) - 6 := by linarith
    exact le_trans this (le_max_right _ _)

theorem arith_ge_step (n L : ℕ) (hn : 3 ≤ n) (h : n ≤ 2*L) :
    2*(n:ℝ) + 2*Real.sqrt ((n+11:ℕ):ℝ) - 10 ≤ 2*(n:ℝ) - 4 + (L:ℝ) := by
  set S : ℝ := Real.sqrt ((n+11:ℕ):ℝ) with hS
  have hS2 : S^2 = (n:ℝ) + 11 := by rw [hS, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hLR : ((n:ℝ)) ≤ 2*(L:ℝ) := by exact_mod_cast h
  have hkey : S ≤ ((n:ℝ) + 12)/4 := by
    rw [hS, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hcast : ((n+11:ℕ):ℝ) = (n:ℝ)+11 := by push_cast; ring
    have hnR : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    rw [hcast]; nlinarith
  nlinarith [hkey, hLR]

theorem arith_combine (n L sz : ℕ) (hn : 3 ≤ n)
    (hA : 2*(n:ℝ) - 4 + (L:ℝ) ≤ (sz:ℝ))
    (hB : 2*L < n → 2*(n:ℝ) + 2*Real.sqrt ((n - 2*L + 3 : ℕ):ℝ) - 6 ≤ (sz:ℝ)) :
    2*(n:ℝ) + 2*Real.sqrt ((n+11:ℕ):ℝ) - 10 ≤ (sz:ℝ) := by
  by_cases hlt : 2*L < n
  · have hb := hB hlt
    have hm : max (2*(n:ℝ) - 4 + (L:ℝ))
        (2*(n:ℝ) + 2*Real.sqrt ((n - 2*L + 3 : ℕ):ℝ) - 6) ≤ (sz:ℝ) := max_le hA hb
    exact le_trans (arith_sqrt_step n L hn hlt) hm
  · push Not at hlt
    exact le_trans (arith_ge_step n L hn hlt) hA




theorem foldl2 {α : Type*} (f : α → Fin 2 → α) (x : α) :
    Fin.foldl 2 f x = f (f x 0) 1 := by
  simp only [show (2:ℕ) = 1+1 from rfl, Fin.foldl_succ, Fin.foldl_zero]; rfl

theorem arity_eq {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc) :
    signature.Arity (p.lines g).op = 2 := rfl

theorem andGateDepth_eq {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc) :
    andGateDepth p g
      = max (andWireDepth p (Extract.arg0 p g)) (andWireDepth p (Extract.arg1 p g))
        + andCost (p.lines g).op := by
  have h2 : (p.lines g).eval (depthInterpretation andCost) (fun _ => 0)
      (p.eval (depthInterpretation andCost) (fun _ => 0)) = andGateDepth p g :=
    Program.lines_eval (program := p) (interpretation := depthInterpretation andCost)
      (input := fun _ => 0) (gate := g)
  rw [← h2]; unfold Line.eval depthInterpretation
  rw [Fin.foldl_congr (arity_eq p g), foldl2]; rfl

theorem andWireDepth_arg_zero {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (hd : andWireDepth p (Wire.gate g) = 0) (k : Fin 2) :
    andWireDepth p (Extract.argW p g k) = 0 := by
  have he := andGateDepth_eq p g
  have hd' : andGateDepth p g = 0 := hd
  rw [hd'] at he
  rcases Nat.eq_zero_or_pos (andCost (p.lines g).op) with hc | hc
  · have h0 : andWireDepth p (Extract.arg0 p g) = 0 := by
      have := le_max_left (andWireDepth p (Extract.arg0 p g)) (andWireDepth p (Extract.arg1 p g)); omega
    have h1 : andWireDepth p (Extract.arg1 p g) = 0 := by
      have := le_max_right (andWireDepth p (Extract.arg0 p g)) (andWireDepth p (Extract.arg1 p g)); omega
    fin_cases k
    · simpa [Extract.argW] using h0
    · simpa [Extract.argW] using h1
  · exfalso
    have hand : (p.lines g).op = GateOp.and := by
      cases op_eq : (p.lines g).op with
      | and => rfl
      | or => simp [andCost, op_eq] at hc
    rw [hand, andCost] at he; omega

theorem isOrSum_of_andWireDepth_zero {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc), andWireDepth p w = 0 → Extract.IsOrSum p w := by
  intro w
  induction w using (measure Extract.wIdx).wf.induction with
  | _ w ih =>
    intro hd L hL
    cases w with
    | input j =>
      rw [Extract.oleaves_input, Finset.mem_singleton] at hL; exact ⟨j, hL⟩
    | gate g =>
      rw [Extract.oleaves_gate] at hL
      by_cases hor : Extract.isOrG (p.lines g).op = true
      · rw [ite_eq_left hor] at hL
        rcases Finset.mem_union.mp hL with hL | hL
        · exact ih (Extract.arg0 p g) (Extract.wIdx_arg0_lt p g) (andWireDepth_arg_zero p g hd 0) L hL
        · exact ih (Extract.arg1 p g) (Extract.wIdx_arg1_lt p g) (andWireDepth_arg_zero p g hd 1) L hL
      · rw [ite_eq_right hor, Finset.mem_singleton] at hL
        exfalso
        have hand : (p.lines g).op = GateOp.and := Extract.isOrG_false _ hor
        have he := andGateDepth_eq p g
        rw [show andGateDepth p g = 0 from hd, hand, andCost] at he; omega

theorem andWireDepth_le_of_mem_oleaves {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc) (g : Fin gc), Sum.inr g ∈ Extract.oleaves p w →
      andWireDepth p (Wire.gate g) ≤ andWireDepth p w := by
  intro w
  induction w using (measure Extract.wIdx).wf.induction with
  | _ w ih =>
    intro g hg
    cases w with
    | input j => rw [Extract.oleaves_input] at hg; simp at hg
    | gate gp =>
      rw [Extract.oleaves_gate] at hg
      by_cases hor : Extract.isOrG (p.lines gp).op = true
      · rw [ite_eq_left hor] at hg
        rcases Finset.mem_union.mp hg with hg | hg
        · have h1 := ih (Extract.arg0 p gp) (Extract.wIdx_arg0_lt p gp) g hg
          have he := andGateDepth_eq p gp
          rw [show (p.lines gp).op = GateOp.or from (Extract.isOrG_iff _).mp hor, andCost] at he
          have := le_max_left (andWireDepth p (Extract.arg0 p gp)) (andWireDepth p (Extract.arg1 p gp))
          simp only [andWireDepth_gate] at *; omega
        · have h1 := ih (Extract.arg1 p gp) (Extract.wIdx_arg1_lt p gp) g hg
          have he := andGateDepth_eq p gp
          rw [show (p.lines gp).op = GateOp.or from (Extract.isOrG_iff _).mp hor, andCost] at he
          have := le_max_right (andWireDepth p (Extract.arg0 p gp)) (andWireDepth p (Extract.arg1 p gp))
          simp only [andWireDepth_gate] at *; omega
      · rw [ite_eq_right hor, Finset.mem_singleton] at hg
        have : g = gp := by simpa using hg
        subst this; exact le_refl _

/-- Live AND-gate arguments are OR-sums (depth-0) in a depth-3 circuit. -/
theorem liveAnd_args_orSum {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hdepth : andWireDepth p o ≤ 1)
    {g : Fin gc} (hlive : Sum.inr g ∈ Extract.oleaves p o) (k : Fin 2) :
    Extract.IsOrSum p (Extract.argW p g k) := by
  have hand : (p.lines g).op = GateOp.and := Extract.oleaves_inr_is_and p o g hlive
  have hle : andWireDepth p (Wire.gate g) ≤ 1 :=
    (andWireDepth_le_of_mem_oleaves p o g hlive).trans hdepth
  have he := andGateDepth_eq p g
  rw [hand, andCost] at he
  have harg : andWireDepth p (Extract.argW p g k) ≤ 0 := by
    have hmax : max (andWireDepth p (Extract.arg0 p g)) (andWireDepth p (Extract.arg1 p g)) ≤ 0 := by
      simp only [andWireDepth_gate] at hle; omega
    fin_cases k
    · simpa [Extract.argW] using (le_trans (le_max_left _ _) hmax)
    · simpa [Extract.argW] using (le_trans (le_max_right _ _) hmax)
  exact isOrSum_of_andWireDepth_zero p _ (by omega)



/-- The set of *live* `∧`-gates: `∧`-gates that are OR-leaves of the output `o`. -/
noncomputable def liveAnd {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) :
    Finset (Fin gc) := by
  classical
  exact Finset.univ.filter (fun g => (p.lines g).op = GateOp.and ∧ Sum.inr g ∈ Extract.oleaves p o)

theorem mem_liveAnd {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) (g : Fin gc) :
    g ∈ liveAnd p o ↔ (p.lines g).op = GateOp.and ∧ Sum.inr g ∈ Extract.oleaves p o := by
  classical
  simp [liveAnd]

theorem liveAnd_and {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) {g : Fin gc}
    (h : g ∈ liveAnd p o) : (p.lines g).op = GateOp.and := ((mem_liveAnd p o g).mp h).1

theorem liveAnd_live {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) {g : Fin gc}
    (h : g ∈ liveAnd p o) : Sum.inr g ∈ Extract.oleaves p o := ((mem_liveAnd p o g).mp h).2

theorem exists_live_and_true {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, Extract.pval p o x = threshold n 2 x)
    {x : Fin n → Bool} (hx : Extract.pval p o x = true) :
    ∃ g ∈ liveAnd p o, Extract.pval p (Wire.gate g) x = true := by
  classical
  have hov : Extract.ovars p o = ∅ := Extract.ovars_output_empty p o hn hcomp
  rw [Extract.expand] at hx
  obtain ⟨L, hL, hval⟩ := hx
  rcases L with j | g
  · exfalso
    have : j ∈ Extract.ovars p o := (Extract.mem_ovars p o j).mpr hL
    rw [hov] at this; exact absurd this (Finset.notMem_empty j)
  · exact ⟨g, (mem_liveAnd p o g).mpr ⟨Extract.oleaves_inr_is_and p o g hL, hL⟩, hval⟩

/-- The **non-degenerate live AND gates**: AND gates that are OR-leaves of the output and whose two
arguments are nonempty OR-sums of variables (the paper's genuine AND gates in a depth-3 circuit). -/
noncomputable def liveAndFinset {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) :
    Finset (Fin gc) := by
  classical
  exact Finset.univ.filter (fun g => (p.lines g).op = GateOp.and ∧ Sum.inr g ∈ Extract.oleaves p o ∧
    Extract.ovars p (Extract.argW p g 0) ≠ ∅ ∧ Extract.ovars p (Extract.argW p g 1) ≠ ∅)

noncomputable def liveIso {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) :
    Fin (liveAndFinset p o).card ≃o ↥(liveAndFinset p o) := (liveAndFinset p o).orderIsoOfFin rfl

noncomputable def liveGate {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (k : Fin (liveAndFinset p o).card) : Fin gc := (liveIso p o k).1

theorem liveGate_mem {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (k : Fin (liveAndFinset p o).card) : liveGate p o k ∈ liveAndFinset p o := (liveIso p o k).2

theorem liveGate_and {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (k : Fin (liveAndFinset p o).card) : (p.lines (liveGate p o k)).op = GateOp.and := by
  have := liveGate_mem p o k
  simp only [liveAndFinset, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this.1

theorem liveGate_live {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (k : Fin (liveAndFinset p o).card) : Sum.inr (liveGate p o k) ∈ Extract.oleaves p o := by
  have := liveGate_mem p o k
  simp only [liveAndFinset, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this.2.1

theorem liveGate_ovars0 {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (k : Fin (liveAndFinset p o).card) : Extract.ovars p (Extract.argW p (liveGate p o k) 0) ≠ ∅ := by
  have := liveGate_mem p o k
  simp only [liveAndFinset, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this.2.2.1

theorem liveGate_ovars1 {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (k : Fin (liveAndFinset p o).card) : Extract.ovars p (Extract.argW p (liveGate p o k) 1) ≠ ∅ := by
  have := liveGate_mem p o k
  simp only [liveAndFinset, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this.2.2.2

/-- The argument-variable set of the slot `(pidx sl, sl's side)` of the live-AND matrix. -/
noncomputable def amatT {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) :
    Lin.BMat n (2 * (liveAndFinset p o).card) :=
  fun j sl => if ∃ α : Fin 2, sl = Lin.pairCol (Lin.pidx sl) α ∧
      j ∈ Extract.ovars p (Extract.argW p (liveGate p o (Lin.pidx sl)) α)
    then true else false

/-- `amatT` at `pairCol k α` reads the variable set of argument `α` of live gate `k`. -/
theorem amatT_true_iff {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (j : Fin n) (k : Fin (liveAndFinset p o).card) (α : Fin 2) :
    amatT p o j (Lin.pairCol k α)
      = true ↔ j ∈ Extract.ovars p (Extract.argW p (liveGate p o k) α) := by
  classical
  have hp : Lin.pidx (Lin.pairCol k α) = k := Lin.pidx_pairCol k α
  have hcond : (∃ β : Fin 2, Lin.pairCol k α = Lin.pairCol (Lin.pidx (Lin.pairCol k α)) β ∧
      j ∈ Extract.ovars p (Extract.argW p (liveGate p o (Lin.pidx (Lin.pairCol k α))) β))
      ↔ j ∈ Extract.ovars p (Extract.argW p (liveGate p o k) α) := by
    constructor
    · rintro ⟨β, hβ, hj⟩
      rw [hp] at hβ
      rw [hp] at hj
      have hb : α = β := by
        have hv := congrArg Fin.val hβ
        rw [Lin.pairCol_val, Lin.pairCol_val] at hv; omega
      rw [← hb] at hj; exact hj
    · intro hj; refine ⟨α, ?_, ?_⟩
      · rw [hp]
      · rw [hp]; exact hj
  have heq : amatT p o j (Lin.pairCol k α)
      = (if j ∈ Extract.ovars p (Extract.argW p (liveGate p o k) α) then true else false) := by
    unfold amatT
    by_cases h : (∃ β, Lin.pairCol k α = Lin.pairCol (Lin.pidx (Lin.pairCol k α)) β ∧
        j ∈ Extract.ovars p (Extract.argW p (liveGate p o (Lin.pidx (Lin.pairCol k α))) β))
    · rw [if_pos h, if_pos (hcond.mp h)]
    · rw [if_neg h, if_neg (fun hc => h (hcond.mpr hc))]
  rw [heq]
  by_cases h : j ∈ Extract.ovars p (Extract.argW p (liveGate p o k) α)
  · simp [h]
  · simp [h]


/-- **PairTransversal for the live-AND matrix** (no variable in both arguments of a live AND gate). -/
theorem amatT_pairTransversal {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, Extract.pval p o x = threshold n 2 x) :
    Lin.Circuit.PairTransversal (amatT p o) := by
  intro j k hc
  have hand : (p.lines (liveGate p o k)).op = GateOp.and := liveGate_and p o k
  have hlive : Sum.inr (liveGate p o k) ∈ Extract.oleaves p o := liveGate_live p o k
  have h0 : j ∈ Extract.ovars p (Extract.argW p (liveGate p o k) 0) :=
    (amatT_true_iff p o j k 0).mp hc.1
  have h1 : j ∈ Extract.ovars p (Extract.argW p (liveGate p o k) 1) :=
    (amatT_true_iff p o j k 1).mp hc.2
  exact Extract.both_args_gate_not_orleaf p o hn hcomp (liveGate p o k) hand
    (by rw [Extract.argW_zero]; exact h0) (by rw [Extract.argW_one]; exact h1) hlive


/-- `pairCol k α = pairCol k' α' → k = k'`. -/
theorem pairCol_inj_key {m : ℕ} {k k' : Fin m} {α α' : Fin 2}
    (h : Lin.pairCol k α = Lin.pairCol k' α') : k = k' := by
  have := congrArg Lin.pidx h; rwa [Lin.pidx_pairCol, Lin.pidx_pairCol] at this

/-- **PairCovering for the live-AND matrix.**  Distinct variables `j ≠ j'`: at `{j,j'}`, some live AND
gate is true; with OR-sum (depth-0) arguments it separates `j` and `j'` into its two arguments, so the
pair `k` (its index among live gates) is covered on both columns across rows `j`, `j'`. -/
theorem amatT_pairCovering {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hdepth : andWireDepth p o ≤ 1)
    (hcomp : ∀ x, Extract.pval p o x = threshold n 2 x)
    {j j' : Fin n} (hne : j ≠ j') :
    ∃ k : Fin (liveAndFinset p o).card,
      (amatT p o j (Lin.pairCol k 0) = true ∨ amatT p o j' (Lin.pairCol k 0) = true) ∧
      (amatT p o j (Lin.pairCol k 1) = true ∨ amatT p o j' (Lin.pairCol k 1) = true) := by
  classical
  -- output true at {j,j'}
  have htrue : Extract.pval p o (bIndicator ({j, j'} : Finset (Fin n))) = true := by
    rw [hcomp, Extract.threshold_two_two j j' hne]
  obtain ⟨g, hglive, hgtrue⟩ := exists_live_and_true p o hn hcomp htrue
  have hand : (p.lines g).op = GateOp.and := liveAnd_and p o hglive
  -- each argument has j or j'
  have argmem : ∀ α : Fin 2, j ∈ Extract.ovars p (Extract.argW p g α) ∨ j' ∈ Extract.ovars p (Extract.argW p g α) := by
    intro α
    rw [Extract.pval_gate_and p g hand, Bool.and_eq_true] at hgtrue
    have hu : Extract.pval p (Extract.argW p g α) (bIndicator ({j, j'})) = true := by
      fin_cases α
      · simpa [Extract.argW] using hgtrue.1
      · simpa [Extract.argW] using hgtrue.2
    have h2 := (Extract.pval_orSum p (liveAnd_args_orSum p o hdepth (liveAnd_live p o hglive) α) (bIndicator ({j, j'}))).mp hu
    obtain ⟨v, hv, hx⟩ := h2
    rw [bIndicator_apply, decide_eq_true_eq] at hx
    rcases Finset.mem_insert.mp hx with h | h
    · left; rw [← h]; exact hv
    · right; rw [Finset.mem_singleton] at h; rw [← h]; exact hv
  have hsep := Extract.live_sep_of_arg_mem (k := g) o hn hcomp hne hand
    (liveAnd_live p o hglive) (argmem 0) (argmem 1)
  have hsep0 : Extract.ovars p (Extract.argW p g 0) ≠ ∅ := by
    rcases hsep with ⟨h0, _⟩ | ⟨_, h0⟩ <;> exact Finset.ne_empty_of_mem h0
  have hsep1 : Extract.ovars p (Extract.argW p g 1) ≠ ∅ := by
    rcases hsep with ⟨_, h0⟩ | ⟨h0, _⟩ <;> exact Finset.ne_empty_of_mem h0
  have hgmem : g ∈ liveAndFinset p o := by
    rw [liveAndFinset, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hand, liveAnd_live p o hglive, hsep0, hsep1⟩
  obtain ⟨k, hk⟩ := (liveIso p o).surjective ⟨g, hgmem⟩
  have hgk : liveGate p o k = g := by simp only [liveGate, hk]
  refine ⟨k, ?_, ?_⟩
  · rcases hsep with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; rw [amatT_true_iff, hgk]; exact h0
    · right; rw [amatT_true_iff, hgk]; exact h1
  · rcases hsep with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · right; rw [amatT_true_iff, hgk]; exact h1
    · left; rw [amatT_true_iff, hgk]; exact h0

/-- Some live AND gate uses variable `j` (every variable feeds the output through a live gate). -/
theorem exists_live_slot_of_var {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hdepth : andWireDepth p o ≤ 1)
    (hcomp : ∀ x, Extract.pval p o x = threshold n 2 x)
    (j : Fin n) :
    ∃ k : Fin (liveAndFinset p o).card, ∃ α : Fin 2,
      amatT p o j (Lin.pairCol k α) = true := by
  classical
  -- choose j' ≠ j
  obtain ⟨j', hj'⟩ : ∃ j' : Fin n, j' ≠ j := by
    by_contra h; push Not at h
    have hc : ∀ a : Fin n, a = j := h
    have : (Finset.univ : Finset (Fin n)).card ≤ 1 := by
      rw [Finset.card_le_one]; intro a _ b _; rw [hc a, hc b]
    rw [Finset.card_univ, Fintype.card_fin] at this; omega
  have htrue : Extract.pval p o (bIndicator ({j, j'} : Finset (Fin n))) = true := by
    rw [hcomp, Extract.threshold_two_two j j' (Ne.symm hj')]
  obtain ⟨g, hglive, hgtrue⟩ := exists_live_and_true p o hn hcomp htrue
  have hand : (p.lines g).op = GateOp.and := liveAnd_and p o hglive
  have argmem : ∀ α : Fin 2, j ∈ Extract.ovars p (Extract.argW p g α) ∨ j' ∈ Extract.ovars p (Extract.argW p g α) := by
    intro α
    rw [Extract.pval_gate_and p g hand, Bool.and_eq_true] at hgtrue
    have hu : Extract.pval p (Extract.argW p g α) (bIndicator ({j, j'})) = true := by
      fin_cases α
      · simpa [Extract.argW] using hgtrue.1
      · simpa [Extract.argW] using hgtrue.2
    obtain ⟨v, hv, hx⟩ := (Extract.pval_orSum p (liveAnd_args_orSum p o hdepth (liveAnd_live p o hglive) α) (bIndicator ({j, j'}))).mp hu
    rw [bIndicator_apply, decide_eq_true_eq] at hx
    rcases Finset.mem_insert.mp hx with h | h
    · left; rw [← h]; exact hv
    · right; rw [Finset.mem_singleton] at h; rw [← h]; exact hv
  have hsep := Extract.live_sep_of_arg_mem (k := g) o hn hcomp (Ne.symm hj') hand
    (liveAnd_live p o hglive) (argmem 0) (argmem 1)
  have hsep0 : Extract.ovars p (Extract.argW p g 0) ≠ ∅ := by
    rcases hsep with ⟨h0, _⟩ | ⟨_, h0⟩ <;> exact Finset.ne_empty_of_mem h0
  have hsep1 : Extract.ovars p (Extract.argW p g 1) ≠ ∅ := by
    rcases hsep with ⟨_, h0⟩ | ⟨h0, _⟩ <;> exact Finset.ne_empty_of_mem h0
  have hgmem : g ∈ liveAndFinset p o := by
    rw [liveAndFinset, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hand, liveAnd_live p o hglive, hsep0, hsep1⟩
  obtain ⟨k, hk⟩ := (liveIso p o).surjective ⟨g, hgmem⟩
  have hgk : liveGate p o k = g := by simp only [liveGate, hk]
  -- j in argW g α for some α; and j' in the opposite
  rcases hsep with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨k, 0, by rw [amatT_true_iff, hgk]; exact h0⟩
  · exact ⟨k, 1, by rw [amatT_true_iff, hgk]; exact h0⟩


/-- No zero column of `amatT`: every live AND-gate argument is a nonempty OR-sum (so each slot has a
variable). This is the depth-3 normal form: AND-gate inputs are computed by first-layer OR-gates from
nonempty matrix rows. -/
theorem amatT_no_zero_col {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (j : Fin (2 * (liveAndFinset p o).card)) :
    ∃ i : Fin n, amatT p o i j = true := by
  classical
  rcases Lin.pairCol_pidx j with h0 | h0
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (liveGate_ovars0 p o (Lin.pidx j))
    refine ⟨i, ?_⟩
    rw [h0, amatT_true_iff]; exact hi
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (liveGate_ovars1 p o (Lin.pidx j))
    refine ⟨i, ?_⟩
    rw [h0, amatT_true_iff]; exact hi


/-- **Theorem 3 (depth-3 lower bound), via the two arms.**  Given
* the live-AND matrix `Aᵀ = amatT` (shape `n × 2L'`) with the three Lemma-3 conditions,
* the cost decomposition `linComplexity(amatT) + (n−1) ≤ gc` (Lemma-3 arm: first-layer ORs + AND gates
  + third-layer OR tree, `= C⁺(A) + 2L' − 1 ≤ size` with `A = amatTᵀ`),
* Yao's arm `2n − 4 + andCard p ≤ gc`,
we get `2n + 2√(n+11) − 10 ≤ gc`. -/
theorem theorem3_core {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 3 ≤ n)
    (htrans : Lin.Circuit.PairTransversal (amatT p o))
    (hcover : Lin.Circuit.PairCovering (amatT p o))
    (hcol : ∀ j : Fin (2 * (liveAndFinset p o).card), ∃ i, amatT p o i j = true)
    (hcost : Lin.linComplexity (amatT p o) + (n - 1) ≤ gc)
    (hYao : 2*(n:ℝ) - 4 + (Extract.andCard p : ℝ) ≤ (gc:ℝ))
    (hLle : (liveAndFinset p o).card ≤ Extract.andCard p) :
    2*(n:ℝ) + 2*Real.sqrt ((n+11:ℕ):ℝ) - 10 ≤ (gc:ℝ) := by
  apply arith_combine n (Extract.andCard p) gc hn hYao
  intro h2L
  -- Lemma-3 arm; need 2L' < n. We know 2L' ≤ 2L = 2·andCard < n.
  have h2L' : 2 * (liveAndFinset p o).card < n := by
    have : 2 * (liveAndFinset p o).card ≤ 2 * Extract.andCard p := by omega
    omega
  have hlem := Lin.Circuit.L3.lemma3 (amatT p o) htrans hcover hcol hn h2L'
  have hcostR : (Lin.linComplexity (amatT p o) : ℝ) + (n - 1) ≤ (gc : ℝ) := by
    have : ((Lin.linComplexity (amatT p o) + (n - 1) : ℕ):ℝ) ≤ (gc:ℝ) := by exact_mod_cast hcost
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n)] at this
    push_cast at this ⊢; linarith
  have hL'cast : ((n - 2*(liveAndFinset p o).card + 3 : ℕ):ℝ)
      = (n:ℝ) - 2*((liveAndFinset p o).card:ℝ) + 3 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : 2*(liveAndFinset p o).card ≤ n)]; push_cast; ring
  have hLarge : ((n - 2*(Extract.andCard p) + 3 : ℕ):ℝ) ≤ ((n - 2*(liveAndFinset p o).card + 3 : ℕ):ℝ) := by
    have hLleR : ((liveAndFinset p o).card:ℝ) ≤ (Extract.andCard p:ℝ) := by exact_mod_cast hLle
    have h1 : ((n - 2*(Extract.andCard p) + 3 : ℕ):ℝ) ≤ (n:ℝ) - 2*((liveAndFinset p o).card:ℝ) + 3 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : 2*(Extract.andCard p) ≤ n)]; push_cast; linarith
    linarith [hL'cast]
  have hsqrt : Real.sqrt ((n - 2*(Extract.andCard p) + 3 : ℕ):ℝ)
      ≤ Real.sqrt ((n - 2*(liveAndFinset p o).card + 3 : ℕ):ℝ) := Real.sqrt_le_sqrt hLarge
  have hlemR : (n:ℝ) + 2*Real.sqrt ((n - 2*(liveAndFinset p o).card + 3 : ℕ):ℝ) - 5
      ≤ (Lin.linComplexity (amatT p o) : ℝ) := hlem
  linarith [hsqrt, hcostR, hlemR]


/-- `L' = |liveAnd| ≤ andCard` (live AND gates are AND gates). -/
theorem liveCard_le_andCard {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) :
    (liveAndFinset p o).card ≤ Extract.andCard p := by
  classical
  unfold liveAndFinset Extract.andCard
  apply Finset.card_le_card
  intro g hg
  rw [Finset.mem_filter] at hg ⊢
  exact ⟨hg.1, hg.2.1⟩





/-- The set of OR-gates reachable from a wire by descending through OR-gates. -/
noncomputable def orConeSet {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Wire n gc → Finset (Fin gc)
  | .input _ => ∅
  | .gate g =>
    if isOrG (p.lines g).op then insert g (orConeSet p (arg0 p g) ∪ orConeSet p (arg1 p g))
    else ∅
termination_by w => wIdx w
decreasing_by
  · exact wIdx_arg0_lt p g
  · exact wIdx_arg1_lt p g

@[simp] theorem orConeSet_input (p : Cslib.Circuits.Program signature n gc) (j : Fin n) :
    orConeSet p (Wire.input j) = ∅ := by rw [orConeSet]

theorem orConeSet_gate (p : Cslib.Circuits.Program signature n gc) (g : Fin gc) :
    orConeSet p (Wire.gate g) =
      if isOrG (p.lines g).op then insert g (orConeSet p (arg0 p g) ∪ orConeSet p (arg1 p g))
      else ∅ := by rw [orConeSet]

theorem orConeSet_gate_or (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (h : (p.lines g).op = GateOp.or) :
    orConeSet p (Wire.gate g) = insert g (orConeSet p (arg0 p g) ∪ orConeSet p (arg1 p g)) := by
  rw [orConeSet_gate, if_pos (by rw [h]; rfl)]

theorem orConeSet_gate_and (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (h : (p.lines g).op = GateOp.and) : orConeSet p (Wire.gate g) = ∅ := by
  rw [orConeSet_gate, if_neg (by rw [h]; simp [isOrG])]

/-- The AND-leaves reached through OR-gates (mirrors `oleaves`, keeping only AND gates). -/
noncomputable def andLeafSet {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Wire n gc → Finset (Fin gc)
  | .input _ => ∅
  | .gate g =>
    if isOrG (p.lines g).op then andLeafSet p (arg0 p g) ∪ andLeafSet p (arg1 p g)
    else {g}
termination_by w => wIdx w
decreasing_by
  · exact wIdx_arg0_lt p g
  · exact wIdx_arg1_lt p g

@[simp] theorem andLeafSet_input (p : Cslib.Circuits.Program signature n gc) (j : Fin n) :
    andLeafSet p (Wire.input j) = ∅ := by rw [andLeafSet]

theorem andLeafSet_gate (p : Cslib.Circuits.Program signature n gc) (g : Fin gc) :
    andLeafSet p (Wire.gate g) =
      if isOrG (p.lines g).op then andLeafSet p (arg0 p g) ∪ andLeafSet p (arg1 p g) else {g} := by
  rw [andLeafSet]

theorem andLeafSet_gate_or (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (h : (p.lines g).op = GateOp.or) :
    andLeafSet p (Wire.gate g) = andLeafSet p (arg0 p g) ∪ andLeafSet p (arg1 p g) := by
  rw [andLeafSet_gate, if_pos (by rw [h]; rfl)]

theorem andLeafSet_gate_and (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (h : (p.lines g).op = GateOp.and) : andLeafSet p (Wire.gate g) = {g} := by
  rw [andLeafSet_gate, if_neg (by rw [h]; simp [isOrG])]



/-- Every member of `orConeSet p (gate g)` is an OR gate. -/
theorem orConeSet_or_gate {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc) (h : Fin gc), h ∈ orConeSet p w → (p.lines h).op = GateOp.or := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro h hm
    cases w with
    | input j => rw [orConeSet_input] at hm; exact absurd hm (Finset.notMem_empty h)
    | gate g =>
      rw [orConeSet_gate] at hm
      by_cases hor : isOrG (p.lines g).op = true
      · rw [if_pos hor] at hm
        rcases Finset.mem_insert.mp hm with heq | hm'
        · rw [heq]; exact (isOrG_iff _).mp hor
        · rcases Finset.mem_union.mp hm' with hm0 | hm1
          · exact ih (arg0 p g) (wIdx_arg0_lt p g) h hm0
          · exact ih (arg1 p g) (wIdx_arg1_lt p g) h hm1
      · rw [if_neg hor] at hm; exact absurd hm (Finset.notMem_empty h)



theorem andLeafSet_and {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc) (a : Fin gc), a ∈ andLeafSet p w → (p.lines a).op = GateOp.and := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro a ha
    cases w with
    | input j => rw [andLeafSet_input] at ha; exact absurd ha (Finset.notMem_empty a)
    | gate g =>
      rw [andLeafSet_gate] at ha
      by_cases hor : isOrG (p.lines g).op = true
      · rw [if_pos hor] at ha
        rcases Finset.mem_union.mp ha with ha0 | ha1
        · exact ih (arg0 p g) (wIdx_arg0_lt p g) a ha0
        · exact ih (arg1 p g) (wIdx_arg1_lt p g) a ha1
      · rw [if_neg hor] at ha
        rw [Finset.mem_singleton] at ha; rw [ha]; exact isOrG_false _ hor

theorem andLeafSet_parent_or_self {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc) (a : Fin gc), a ∈ andLeafSet p w →
      (∃ h ∈ orConeSet p w, ∃ k : Fin 2, argW p h k = Wire.gate a) ∨ (w = Wire.gate a) := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro a ha
    cases w with
    | input j => rw [andLeafSet_input] at ha; exact absurd ha (Finset.notMem_empty a)
    | gate g =>
      rw [andLeafSet_gate] at ha
      by_cases hor : isOrG (p.lines g).op = true
      · rw [if_pos hor] at ha
        have horg : (p.lines g).op = GateOp.or := (isOrG_iff _).mp hor
        have hc0sub : orConeSet p (arg0 p g) ⊆ orConeSet p (Wire.gate g) := by
          rw [orConeSet_gate_or p g horg]; intro x hx
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
        have hc1sub : orConeSet p (arg1 p g) ⊆ orConeSet p (Wire.gate g) := by
          rw [orConeSet_gate_or p g horg]; intro x hx
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
        rcases Finset.mem_union.mp ha with ha0 | ha1
        · rcases ih (arg0 p g) (wIdx_arg0_lt p g) a ha0 with ⟨h, hh, k, hk⟩ | hself
          · exact Or.inl ⟨h, hc0sub hh, k, hk⟩
          · refine Or.inl ⟨g, ?_, 0, ?_⟩
            · rw [orConeSet_gate_or p g horg]; exact Finset.mem_insert_self _ _
            · rw [argW_zero]; exact hself
        · rcases ih (arg1 p g) (wIdx_arg1_lt p g) a ha1 with ⟨h, hh, k, hk⟩ | hself
          · exact Or.inl ⟨h, hc1sub hh, k, hk⟩
          · refine Or.inl ⟨g, ?_, 1, ?_⟩
            · rw [orConeSet_gate_or p g horg]; exact Finset.mem_insert_self _ _
            · rw [argW_one]; exact hself
      · rw [if_neg hor] at ha
        rw [Finset.mem_singleton] at ha; exact Or.inr (by rw [ha])

theorem orConeSet_parent_or_self {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc) (h : Fin gc), h ∈ orConeSet p w →
      (w = Wire.gate h) ∨ (∃ h' ∈ orConeSet p w, ∃ k : Fin 2, argW p h' k = Wire.gate h) := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro h hh
    cases w with
    | input j => rw [orConeSet_input] at hh; exact absurd hh (Finset.notMem_empty h)
    | gate g =>
      rw [orConeSet_gate] at hh
      by_cases hor : isOrG (p.lines g).op = true
      · rw [if_pos hor] at hh
        have horg : (p.lines g).op = GateOp.or := (isOrG_iff _).mp hor
        have hc0sub : orConeSet p (arg0 p g) ⊆ orConeSet p (Wire.gate g) := by
          rw [orConeSet_gate_or p g horg]; intro x hx
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
        have hc1sub : orConeSet p (arg1 p g) ⊆ orConeSet p (Wire.gate g) := by
          rw [orConeSet_gate_or p g horg]; intro x hx
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
        rcases Finset.mem_insert.mp hh with heq | hh'
        · exact Or.inl (by rw [heq])
        · rcases Finset.mem_union.mp hh' with hh0 | hh1
          · rcases ih (arg0 p g) (wIdx_arg0_lt p g) h hh0 with hself | ⟨h', hh', k, hk⟩
            · refine Or.inr ⟨g, ?_, 0, ?_⟩
              · rw [orConeSet_gate_or p g horg]; exact Finset.mem_insert_self _ _
              · rw [argW_zero]; exact hself
            · exact Or.inr ⟨h', hc0sub hh', k, hk⟩
          · rcases ih (arg1 p g) (wIdx_arg1_lt p g) h hh1 with hself | ⟨h', hh', k, hk⟩
            · refine Or.inr ⟨g, ?_, 1, ?_⟩
              · rw [orConeSet_gate_or p g horg]; exact Finset.mem_insert_self _ _
              · rw [argW_one]; exact hself
            · exact Or.inr ⟨h', hc1sub hh', k, hk⟩
      · rw [if_neg hor] at hh; exact absurd hh (Finset.notMem_empty h)



/-- Every cone OR gate has `ovars` contained in `ovars` of the root wire. -/
theorem orConeSet_ovars_subset {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc) (h : Fin gc), h ∈ orConeSet p w →
      ovars p (Wire.gate h) ⊆ ovars p w := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro h hm
    cases w with
    | input j => rw [orConeSet_input] at hm; exact absurd hm (Finset.notMem_empty h)
    | gate g =>
      rw [orConeSet_gate] at hm
      by_cases hor : isOrG (p.lines g).op = true
      · rw [if_pos hor] at hm
        have horg : (p.lines g).op = GateOp.or := (isOrG_iff _).mp hor
        have hov : ovars p (Wire.gate g) = ovars p (arg0 p g) ∪ ovars p (arg1 p g) :=
          ovars_gate_or p g horg
        rcases Finset.mem_insert.mp hm with heq | hm'
        · rw [heq, hov]
        · rw [hov]
          rcases Finset.mem_union.mp hm' with hm0 | hm1
          · exact Finset.Subset.trans (ih (arg0 p g) (wIdx_arg0_lt p g) h hm0)
              (Finset.subset_union_left)
          · exact Finset.Subset.trans (ih (arg1 p g) (wIdx_arg1_lt p g) h hm1)
              (Finset.subset_union_right)
      · rw [if_neg hor] at hm; exact absurd hm (Finset.notMem_empty h)





/-- For an OR gate `g`, every AND-leaf `a ∈ andLeafSet p (gate g)` has a parent slot `(h,k)` with
`h ∈ orConeSet p (gate g)` and `argW p h k = gate a`. -/
theorem andLeaf_parent_slot {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (horg : (p.lines g).op = GateOp.or) (a : Fin gc) (ha : a ∈ andLeafSet p (Wire.gate g)) :
    ∃ s : Fin gc × Fin 2, s.1 ∈ orConeSet p (Wire.gate g) ∧ argW p s.1 s.2 = Wire.gate a := by
  rcases andLeafSet_parent_or_self p (Wire.gate g) a ha with ⟨h, hh, k, hk⟩ | hself
  · exact ⟨(h, k), hh, hk⟩
  · exfalso
    have hand := andLeafSet_and p (Wire.gate g) a ha
    have hand2 : (p.lines g).op = GateOp.and := by
      simp only [Wire.gate.injEq] at hself; rw [hself]; exact hand
    rw [hand2] at horg; exact absurd horg (by simp)

/-- **The output-cone OR count.**  In the OR-cone of a wire, the number of AND-leaves is at most
one more than the number of OR-gates. -/
theorem andLeafSet_card_le {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc), (andLeafSet p w).card ≤ (orConeSet p w).card + 1 := by
  intro w
  cases w with
  | input j => simp
  | gate g =>
    show (andLeafSet p (Wire.gate g)).card ≤ (orConeSet p (Wire.gate g)).card + 1
    by_cases hor : isOrG (p.lines g).op = true
    · have horg : (p.lines g).op = GateOp.or := (isOrG_iff _).mp hor
      set A := andLeafSet p (Wire.gate g) with hA
      set C := orConeSet p (Wire.gate g) with hC
      have hgC : g ∈ C := by rw [hC, orConeSet_gate_or p g horg]; exact Finset.mem_insert_self _ _
      set D := A ∪ C.erase g with hD
      have hex : ∀ x ∈ D, ∃ s : Fin gc × Fin 2, s.1 ∈ C ∧ argW p s.1 s.2 = Wire.gate x := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxA | hxC
        · exact andLeaf_parent_slot p g horg x (hA ▸ hxA)
        · have hxC' : x ∈ C := Finset.mem_of_mem_erase hxC
          have hxne : x ≠ g := Finset.ne_of_mem_erase hxC
          have hxCg : x ∈ orConeSet p (Wire.gate g) := hC ▸ hxC'
          rcases orConeSet_parent_or_self p (Wire.gate g) x hxCg with hself | ⟨h, hh, k, hk⟩
          · exfalso; apply hxne; simp only [Wire.gate.injEq] at hself; exact hself.symm
          · exact ⟨(h, k), hh, hk⟩
      set slot : Fin gc → Fin gc × Fin 2 := fun x =>
        if hx : ∃ s : Fin gc × Fin 2, s.1 ∈ C ∧ argW p s.1 s.2 = Wire.gate x
        then Classical.choose hx else (g, 0) with hslot
      have hslot_spec : ∀ x ∈ D, (slot x).1 ∈ C ∧ argW p (slot x).1 (slot x).2 = Wire.gate x := by
        intro x hx
        have hx' := hex x hx
        simp only [hslot]; rw [dif_pos hx']; exact Classical.choose_spec hx'
      have hinj : Set.InjOn slot ↑D := by
        intro x hx y hy hxy
        have hx' := hslot_spec x (Finset.mem_coe.mp hx)
        have hy' := hslot_spec y (Finset.mem_coe.mp hy)
        have : Wire.gate (inputCount := n) x = Wire.gate (inputCount := n) y := by
          rw [← hx'.2, ← hy'.2, hxy]
        simpa only [Wire.gate.injEq] using this
      have hmap : Set.MapsTo slot ↑D ↑(C ×ˢ (Finset.univ : Finset (Fin 2))) := by
        intro x hx
        have hx' := hslot_spec x (Finset.mem_coe.mp hx)
        exact Finset.mem_product.mpr ⟨hx'.1, Finset.mem_univ _⟩
      have hcard := Finset.card_le_card_of_injOn slot hmap hinj
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
      have hdisj : Disjoint A (C.erase g) := by
        rw [Finset.disjoint_left]
        intro x hxa hxc
        have hand : (p.lines x).op = GateOp.and := andLeafSet_and p (Wire.gate g) x (hA ▸ hxa)
        have horx : (p.lines x).op = GateOp.or :=
          orConeSet_or_gate p (Wire.gate g) x (hC ▸ Finset.mem_of_mem_erase hxc)
        rw [hand] at horx; exact absurd horx (by simp)
      have hDcard : D.card = A.card + (C.card - 1) := by
        rw [hD, Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hgC]
      have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨g, hgC⟩
      have hfin : A.card ≤ C.card + 1 := by
        rw [hDcard] at hcard; omega
      rw [hA, hC] at hfin
      exact hfin
    · have hand : (p.lines g).op = GateOp.and := isOrG_false _ hor
      rw [andLeafSet_gate_and p g hand, orConeSet_gate_and p g hand]
      simp




/-- Membership correspondence: `andLeafSet` = the AND-gates among `oleaves`. -/
theorem mem_andLeafSet_iff {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc) (g : Fin gc), g ∈ andLeafSet p w ↔ Sum.inr g ∈ Extract.oleaves p w := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro g
    cases w with
    | input j =>
      rw [andLeafSet_input, Extract.oleaves_input]
      simp
    | gate g0 =>
      rw [andLeafSet_gate, Extract.oleaves_gate]
      by_cases hor : isOrG (p.lines g0).op = true
      · rw [if_pos hor, if_pos hor]
        rw [Finset.mem_union, Finset.mem_union]
        constructor
        · intro h; rcases h with h | h
          · exact Or.inl ((ih (arg0 p g0) (wIdx_arg0_lt p g0) g).mp h)
          · exact Or.inr ((ih (arg1 p g0) (wIdx_arg1_lt p g0) g).mp h)
        · intro h; rcases h with h | h
          · exact Or.inl ((ih (arg0 p g0) (wIdx_arg0_lt p g0) g).mpr h)
          · exact Or.inr ((ih (arg1 p g0) (wIdx_arg1_lt p g0) g).mpr h)
      · rw [if_neg hor, if_neg hor]
        constructor
        · intro h; rw [Finset.mem_singleton] at h; rw [h]; exact Finset.mem_singleton_self _
        · intro h; rw [Finset.mem_singleton] at h; exact Finset.mem_singleton.mpr (Sum.inr.inj h)



/-- `andLeafSet` counts exactly the live AND gates. -/
theorem andLeafSet_eq_liveAndFinset {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) : andLeafSet p o = liveAnd p o := by
  apply Finset.ext
  intro g
  rw [mem_andLeafSet_iff, mem_liveAnd]
  constructor
  · intro h; exact ⟨(oleaves_inr_is_and p o g h), h⟩
  · intro h; exact h.2

/-- Cone OR gates have `ovars ⊆ ovars o`. -/
theorem orConeSet_ovars_sub {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    {h : Fin gc} (hh : h ∈ orConeSet p o) : ovars p (Wire.gate h) ⊆ ovars p o :=
  orConeSet_ovars_subset p o h hh

/-- Cone OR gates have `ovars = ∅` when the output does. -/
theorem orConeSet_ovars_eq_empty {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hov : ovars p o = ∅) {h : Fin gc} (hh : h ∈ orConeSet p o) : ovars p (Wire.gate h) = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr (fun j hj =>
    (Finset.eq_empty_iff_forall_notMem.mp hov) j (orConeSet_ovars_sub p o hh hj))

/-- Cone OR gates are not in `orGates` (which requires nonempty `ovars`). -/
theorem orConeSet_not_mem_orGates {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hov : ovars p o = ∅) {h : Fin gc} (hh : h ∈ orConeSet p o) : h ∉ orGates p := by
  classical
  intro hmem
  unfold orGates at hmem
  rw [Finset.mem_filter, Finset.mem_filter] at hmem
  exact hmem.2 (orConeSet_ovars_eq_empty p o hov hh)



/-- The all-OR-gates finset. -/
noncomputable def allOr {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) : Finset (Fin gc) := by
  classical exact Finset.univ.filter (fun m => (p.lines m).op = GateOp.or)

theorem allOr_card {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    (allOr p).card + Extract.andCard p = gc := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin gc))) (p := fun m => (p.lines m).op = GateOp.or)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hnot : (Finset.univ.filter (fun m : Fin gc => ¬ (p.lines m).op = GateOp.or)).card
      = Extract.andCard p := by
    rw [show (Finset.univ.filter (fun m : Fin gc => ¬ (p.lines m).op = GateOp.or))
          = (Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and)) from by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases (p.lines a).op <;> simp <;> rfl]
    rfl
  rw [hnot] at h
  rw [allOr]
  omega

theorem orGates_subset_allOr {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    orGates p ⊆ allOr p := by
  classical
  intro x hx
  simp only [allOr, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [orGates, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hx.1

/-- Cone ORs are all-OR gates (already), and the cone count is bounded by all OR gates. -/
theorem orConeSet_card_le_allOr {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) :
    (orConeSet p o).card ≤ (allOr p).card := by
  classical
  apply Finset.card_le_card
  intro x hx
  simp only [allOr, Finset.mem_filter, Finset.mem_univ, true_and]
  exact orConeSet_or_gate p o x hx



/-- Each live gate's argument wire is in `Arows` (it is a nonempty AND-argument). -/
theorem liveGate_arg_mem_Arows {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (k : Fin (liveAndFinset p o).card) (α : Fin 2) :
    Extract.argW p (liveGate p o k) α ∈ Arows p := by
  rw [mem_Arows_iff]
  refine ⟨⟨liveGate p o k, ?_, liveGate_and p o k⟩, ?_⟩
  · fin_cases α
    · exact Or.inl (by simp only [Extract.argW]; rfl)
    · exact Or.inr (by simp only [Extract.argW]; rfl)
  · fin_cases α
    · simp only [Extract.argW]; exact liveGate_ovars0 p o k
    · simp only [Extract.argW]; exact liveGate_ovars1 p o k



theorem liveAndFinset_subset_liveAnd {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) :
    liveAndFinset p o ⊆ liveAnd p o := by
  classical
  intro g hg
  simp only [liveAndFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rw [mem_liveAnd]
  exact ⟨hg.1, hg.2.1⟩

/-- `L' ≤ orConeSet.card + 1`, the third-layer count. -/
theorem liveCard_le_orConeSet {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) :
    (liveAndFinset p o).card ≤ (orConeSet p o).card + 1 := by
  classical
  have h1 : (liveAndFinset p o).card ≤ (andLeafSet p o).card := by
    rw [andLeafSet_eq_liveAndFinset]
    exact Finset.card_le_card (liveAndFinset_subset_liveAnd p o)
  have h2 := andLeafSet_card_le p o
  omega



/-- The transposed matrix `Aᵀ = amatTᵀ` (`2L' × n`), rows = live slots. -/
noncomputable def amatTT {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) :
    Lin.BMat (2 * (liveAndFinset p o).card) n :=
  fun i j => amatT p o j i

/-- `amatT` has no zero row (each variable occurs in some live slot). -/
theorem amatT_no_zero_row {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hdepth : andWireDepth p o ≤ 1)
    (hcomp : ∀ x, Extract.pval p o x = threshold n 2 x)
    (i : Fin n) : ∃ j : Fin (2 * (liveAndFinset p o).card), amatT p o i j = true := by
  obtain ⟨k, α, hk⟩ := exists_live_slot_of_var p o hn hdepth hcomp i
  exact ⟨Lin.pairCol k α, hk⟩

/-- `B p` computes `amatTT` (each row of `amatTT` is a live-slot argument function, which is a row of
`Amat`). -/
theorem B_computes_amatTT {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) :
    Lin.Computes (B p) (amatTT p o) := by
  classical
  intro i
  -- slot i decodes to (k, α)
  obtain ⟨k, α, hk⟩ : ∃ (k : Fin (liveAndFinset p o).card) (α : Fin 2),
      i = Lin.pairCol k α := by
    rcases Lin.pairCol_pidx i with h | h
    · exact ⟨Lin.pidx i, 0, h⟩
    · exact ⟨Lin.pidx i, 1, h⟩
  -- argW(liveGate k) α is in Arows; find its row index
  have hmem := liveGate_arg_mem_Arows p o k α
  obtain ⟨ri, hri⟩ := (rowEquiv p).surjective ⟨Extract.argW p (liveGate p o k) α, hmem⟩
  have hrow : rowWire p ri = Extract.argW p (liveGate p o k) α := by
    simp only [rowWire, hri]
  obtain ⟨v, hv⟩ := B_repr_row p ri
  refine ⟨v, ?_⟩
  rw [hv]
  funext j
  rw [Amat_apply, hrow]
  show decide (j ∈ Extract.ovars p (Extract.argW p (liveGate p o k) α)) = amatTT p o i j
  -- goal: decide (j ∈ ovars(argW ...)) = amatTT p o i j
  rw [hk]
  simp only [amatTT]
  have hiff := amatT_true_iff p o j k α
  by_cases h : j ∈ Extract.ovars p (Extract.argW p (liveGate p o k) α)
  · rw [decide_eq_true h]; exact (hiff.mpr h).symm
  · have hd : decide (j ∈ Extract.ovars p (Extract.argW p (liveGate p o k) α)) = false := by
      rw [decide_eq_false_iff_not]; exact h
    rw [hd]
    have hnt : amatT p o j (Lin.pairCol k α) = false := by
      rw [Bool.eq_false_iff]
      intro hc; exact h (hiff.mp hc)
    rw [hnt]



theorem linComplexity_amatTT_le {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) :
    Lin.linComplexity (amatTT p o) ≤ (orGates p).card := by
  have hmem : (B p).equivComplexity ∈
      { k | ∃ C : Lin.Circuit n, C.equivComplexity = k ∧ Lin.Computes C (amatTT p o) } :=
    ⟨B p, rfl, B_computes_amatTT p o⟩
  exact (Nat.sInf_le hmem).trans (B_equiv_le p)



/-- `orGates`, cone-ORs, and AND-gates are pairwise disjoint (all subsets of the OR gates or AND
gates), so their cardinalities sum to at most `gc`. -/
theorem gate_partition {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hov : ovars p o = ∅) :
    (orGates p).card + (orConeSet p o).card + Extract.andCard p ≤ gc := by
  classical
  -- orGates and orConeSet are both subsets of allOr; andCard counts the AND gates.
  -- allOr.card + andCard = gc.  So it suffices orGates ∪ orCone ⊆ allOr as a sum bound.
  have h1 : (orGates p).card + (orConeSet p o).card ≤ (allOr p).card := by
    -- orGates and orConeSet disjoint (ovars), both ⊆ allOr
    have hsub1 : orGates p ⊆ allOr p := orGates_subset_allOr p
    have hsub2 : orConeSet p o ⊆ allOr p := by
      intro x hx; simp only [allOr, Finset.mem_filter, Finset.mem_univ, true_and]
      exact orConeSet_or_gate p o x hx
    have hdisj : Disjoint (orGates p) (orConeSet p o) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact orConeSet_not_mem_orGates p o hov hx2 hx1
    have hunion : (orGates p ∪ orConeSet p o).card = (orGates p).card + (orConeSet p o).card :=
      Finset.card_union_of_disjoint hdisj
    have hle : (orGates p ∪ orConeSet p o).card ≤ (allOr p).card :=
      Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    omega
  have h2 : (allOr p).card + Extract.andCard p = gc := allOr_card p
  omega



/-- `C⁺(Aᵀ) + 2L' − 1 ≤ gc` where `Aᵀ = amatTT`. -/
theorem cost_amatTT {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hov : ovars p o = ∅) (hLpos : 1 ≤ (liveAndFinset p o).card) :
    Lin.linComplexity (amatTT p o) + (2 * (liveAndFinset p o).card - 1) ≤ gc := by
  have hlin : Lin.linComplexity (amatTT p o) ≤ (orGates p).card := linComplexity_amatTT_le p o
  have hpart := gate_partition p o hov
  have hc := liveCard_le_orConeSet p o
  have hLa := liveCard_le_andCard p o
  omega



/-- `amatT = (amatTT)ᵀ` definitionally. -/
theorem amatT_eq_amatTT_transpose {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) :
    (fun (j : Fin n) (i : Fin (2 * (liveAndFinset p o).card)) => amatTT p o i j) = amatT p o := rfl

/-- **The depth-3 gate count `hcost`.**  `C⁺(amatT) + (n−1) ≤ gc`. -/
theorem hcost_holds {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hov : ovars p o = ∅)
    (hrow : ∀ i : Fin n, ∃ j, amatT p o i j = true)
    (hcol : ∀ j : Fin (2 * (liveAndFinset p o).card), ∃ i, amatT p o i j = true)
    (hLpos : 1 ≤ (liveAndFinset p o).card) :
    Lin.linComplexity (amatT p o) + (n - 1) ≤ gc := by
  -- transposition: linComplexity(amatT) = linComplexity(amatTT) + 2L' - n
  have hrowT : ∀ i : Fin (2 * (liveAndFinset p o).card), ∃ j : Fin n, amatTT p o i j = true := hcol
  have hcolT : ∀ j : Fin n, ∃ i : Fin (2 * (liveAndFinset p o).card), amatTT p o i j = true := hrow
  have htp := Lin.transpose_principle (amatTT p o) hrowT hcolT
  -- (amatTT)ᵀ = amatT, so linComplexity(amatTTᵀ) = linComplexity(amatT)
  have htp' : Lin.linComplexity (amatT p o) + n = Lin.linComplexity (amatTT p o) + 2 * (liveAndFinset p o).card := by
    have := htp
    simp only [amatTT] at this ⊢
    convert this using 2
  have hc := cost_amatTT p o hov hLpos
  -- linComplexity(amatT) + (n-1) = linComplexity(amatTT) + 2L' - 1
  have hkey : Lin.linComplexity (amatT p o) + (n - 1)
      = Lin.linComplexity (amatTT p o) + (2 * (liveAndFinset p o).card - 1) := by
    omega
  rw [hkey]; exact hc



/-- `L' ≥ 1` when there is at least one variable and `amatT` has no zero row. -/
theorem liveCard_pos {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 1 ≤ n) (hrow : ∀ i : Fin n, ∃ j : Fin (2 * (liveAndFinset p o).card), amatT p o i j = true) :
    1 ≤ (liveAndFinset p o).card := by
  obtain ⟨j, _⟩ := hrow ⟨0, hn⟩
  have := j.isLt
  omega



/-- **Theorem 3 (unconditional).**  Any depth-3 `{∧,∨}`-circuit computing `T_n²` (`n ≥ 3`) has
`2n + 2√(n+11) − 10 ≤ size`. -/
theorem theorem3 (n : ℕ) (hn : 3 ≤ n) (c : Circuit n 1)
    (hdepth : Depth3 c) (hc : c.Computes interp (single (threshold n 2))) :
    2*(n:ℝ) + 2*Real.sqrt ((n+11:ℕ):ℝ) - 10 ≤ (c.size:ℝ) := by
  let o : Wire n c.size := c.outputs ⟨0, by omega⟩
  have hcomp : ∀ x, Extract.pval c.program o x = threshold n 2 x := by
    intro x
    show c.eval interp x ⟨0, by omega⟩ = threshold n 2 x
    have := hc x
    rw [show c.eval interp x = single (threshold n 2) x from this]; rfl
  have hd : andWireDepth c.program o ≤ 1 := hdepth
  have hov : ovars c.program o = ∅ := ovars_output_empty c.program o (by omega) hcomp
  have htrans := amatT_pairTransversal c.program o (by omega) hcomp
  have hcover : Lin.Circuit.PairCovering (amatT c.program o) :=
    fun i i' hne => amatT_pairCovering c.program o (by omega) hd hcomp hne
  have hcol := amatT_no_zero_col c.program o
  have hrow := amatT_no_zero_row c.program o (by omega) hd hcomp
  have hLpos := liveCard_pos c.program o (by omega) hrow
  have hcost := hcost_holds c.program o (by omega) hov hrow hcol hLpos
  have hYao : 2*(n:ℝ) - 4 + (Extract.andCard c.program : ℝ) ≤ (c.size:ℝ) := by
    have hsplit := size_eq_and_add_or c
    have hY := Yao.horBound_cslib n (by omega) c hc
    have hYr : 2*(n:ℝ) - 4 ≤ (circuitOpCount isOr c : ℝ) := by
      have h1 : ((2*n - 4 : ℕ):ℝ) ≤ (circuitOpCount isOr c : ℝ) := by exact_mod_cast hY
      rw [Nat.cast_sub (by omega : 4 ≤ 2*n), Nat.cast_mul, Nat.cast_ofNat] at h1
      push_cast at h1 ⊢; linarith
    have hLR : (Extract.andCard c.program : ℝ) = (circuitOpCount isAnd c : ℝ) := by
      rw [Extract.andCard_eq_circuitOpCount]
    have hsz : (c.size:ℝ) = (circuitOpCount isAnd c:ℝ) + (circuitOpCount isOr c:ℝ) := by
      rw [hsplit]; push_cast; ring
    linarith [hYr, hLR, hsz]
  have hLle := liveCard_le_andCard c.program o
  exact theorem3_core c.program o hn htrans hcover hcol hcost hYao hLle


end T3
end ThreshMon
