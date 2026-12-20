/-
Copyright (c) 2026 ReasLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Cslib.Computability.Circuit.Complexity
import Cslib.Computability.Circuit.Boolean.Synthesis
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-!
# Monotone Boolean circuits and threshold functions: basic definitions

Foundational layer of the project, imported by the theorem files
`ThreshMon/Theorem1.lean`, `ThreshMon/Theorem2.lean`, `ThreshMon/Theorem3.lean` and
`ThreshMon/Theorem4.lean`.  It collects the definitions shared by all of them together with
the Section 3–4 machinery that is used by more than one theorem:

* the monotone basis `{∧, ∨}`, the circuit/program types and the `ℕ∞`-valued complexity
  (`ThreshMon.GateOp`, `signature`, `interp`, `Circuit`, `Program`, `Line`, `complexity`);
* the Hamming weight and threshold functions `T_n^k` (`weight`, `threshold`);
* the disjunction bound `C(T_n^1) ≤ n - 1` (`threshold_one_complexity_le`);
* the linear circuit for `T_n^2`, `C(T_n^2) ≤ 3n - 4` (`threshold_two_complexity_le`);
* the **grid decomposition** of `T_n^2` into row/column disjunctions together with its
  circuit-composition bounds (`numRows`, `rowOr`, `colOr`, `threshold_two_factor`, `gridVec`,
  `threshold_two_complexity_le_grid`, ...);
* the Boolean-order helpers `bool_le_iff`/`bool_le_true`;
* **`{∨}`-linear circuits and the transposition principle** (Section 3, equation (8)): the linear
  circuit type `ThreshMon.Lin.Circuit`, its complexity `linComplexity`, edge counting, the reverse
  construction `Circuit.star` and the transposition bound `transpose_principle`
  (`C⁺(Aᵀ) + n ≤ C⁺(A) + m`);
* **Lemma 2** of Section 3: implicant/prime-implicant preservation for `{∨, ∧}`-formulas
  (`Form`, `Contains`, `lemma2_i`, `lemma2_ii`, `lemma2_iii`, implicant-form corollaries);
* **Yao's lower bound `C∨(T_n^2) ≥ 2n − 4`** (Wegener, Theorem 3.1(ii)): the flat wire model
  `Yao.BCirc`, the restriction mechanism `Yao.RSt`, Wegener's elimination method, and the
  CSLib bridge `Yao.horBound_cslib`;
* the **shared row-gate / operand-support machinery** used by the lower bounds of Theorem 2 and
  Theorem 3 (the `{∨}`-circuit `support`/`repr` setup, the binary-circuit model `IsBinary`/`binar`,
  the row-gate and operand-pair counting lemmas, `B0`/`B1` operand splitting, and the extract
  layer `Extract` — `arg0`/`arg1`, `pval`, `oleaves`/`ovars`, `expand`, the OR-gate matrix
  `Amat`/`B`, `andCard`, `argW`/`IsOrSum`, `live_sep_of_arg_mem`, `both_args_gate_not_orleaf`);
* **depth-3 circuits and the Section 4 upper bound**: the AND-depth `andDepth`, the class
  `Depth3 c` of `⋁⋀⋁`-circuits, and the level-2 grid construction
  `threshold_two_depth3_sqrt` (`C₃(T_n^2) ≤ 2n + 2√n + O(⁴√n)`).

-/

/-!
# Monotone Boolean circuits and threshold functions

The computational model used throughout the project is set up here: Boolean circuits over
the monotone basis `{∧, ∨}` of binary AND and OR gates, following the informal definition in
`AI_thresh.tex` (directed acyclic graphs of functional elements, inputs marked, outputs
marked, complexity = number of non-input nodes).

The generic circuit theory (topologically ordered straight-line programs, gate-counted size,
composition, and the `ℕ∞`-valued complexity `ecomplexity`) is provided by
`Cslib.Computability.Circuit`.  Here we specialize it to the two-element monotone signature and
record the resulting circuit complexity of a Boolean function.

We take complexity to be `ℕ∞`-valued so that functions not computable over `{∧, ∨}` (for
instance the constant functions, whose monotone circuits would need constant gates) have
complexity `⊤`.  Every threshold function studied below has finite complexity.

## Main definitions

* `ThreshMon.signature`, `ThreshMon.interp`: the basis `{∧, ∨}` and its interpretation.
* `ThreshMon.Circuit n m`: a monotone circuit with `n` inputs and `m` outputs.
* `ThreshMon.complexity f`: the minimal number of gates of a monotone circuit computing `f`.
* `ThreshMon.weight`, `ThreshMon.threshold`: the Hamming weight of an input and the threshold
  function `T_n^k(x) = [x_1 + ⋯ + x_n ≥ k]`.

## Main results

* `ThreshMon.complexity_le_iff`, `ThreshMon.le_complexity_iff`: the defining universal
  properties of `complexity`.
-/

namespace ThreshMon

open Cslib.Circuits

/-! ### The monotone basis -/

/-- The two gates of the monotone Boolean basis. -/
inductive GateOp where
  /-- Binary conjunction. -/
  | and
  /-- Binary disjunction. -/
  | or
  deriving DecidableEq, Fintype, Repr

/-- The signature of the monotone Boolean basis: both gates are binary. -/
def signature : Signature where
  Op := GateOp
  Arity := fun _ => 2

@[simp] theorem signature_arity (op : GateOp) : signature.Arity op = 2 := rfl

/-- The standard interpretation of the monotone basis in `Bool`. -/
def interp : Interpretation signature Bool
  | .and, args => args ⟨0, by simp [signature]⟩ && args ⟨1, by simp [signature]⟩
  | .or, args => args ⟨0, by simp [signature]⟩ || args ⟨1, by simp [signature]⟩

theorem interp_and (args : Fin 2 → Bool) :
    interp .and (fun i => args (Fin.cast (signature_arity .and) i)) = (args 0 && args 1) := by
  simp [interp]

theorem interp_or (args : Fin 2 → Bool) :
    interp .or (fun i => args (Fin.cast (signature_arity .or) i)) = (args 0 || args 1) := by
  simp [interp]

/-- Conjunction costs one gate beyond its arguments. -/
theorem synthesis_and {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool}
    {a b : ℕ} (hf : Synthesis interp s {f} a) (hg : Synthesis interp s {g} b) :
    Synthesis interp s {fun x => f x && g x} (a + b + 1) := by
  simpa [interp] using hf.binary hg (.and : GateOp)

/-- Disjunction costs one gate beyond its arguments. -/
theorem synthesis_or {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool}
    {a b : ℕ} (hf : Synthesis interp s {f} a) (hg : Synthesis interp s {g} b) :
    Synthesis interp s {fun x => f x || g x} (a + b + 1) := by
  simpa [interp] using hf.binary hg (.or : GateOp)

/-- A monotone Boolean circuit with `n` inputs and `m` outputs.

Its `size` is the number of gates (non-input nodes), in accordance with the definition of
circuit complexity in `AI_thresh.tex`. -/
abbrev Circuit (n m : ℕ) : Type := Cslib.Circuits.Circuit signature n m

/-- A monotone program (topologically ordered sequence of gates) with `n` inputs and `g`
gates. -/
abbrev Program (n g : ℕ) : Type := Cslib.Circuits.Program signature n g

/-- A single gate line in the monotone basis. -/
abbrev Line (n g : ℕ) : Type := Cslib.Circuits.Line signature n g


/-- A disjunction of a nonempty finite family of synthesizable functions.  The cost is
`|s| * c + (|s| - 1)`: `c` gates for each summand and one gate for each of the `|s| - 1`
binary disjunctions. -/
theorem synthesis_orFinset_of_nonempty {n : ℕ} (idx : Finset (Fin n)) (hne : idx.Nonempty)
    (f : Fin n → (Fin n → Bool) → Bool) (c : ℕ)
    (h : ∀ i ∈ idx, Synthesis interp (inputs n) {f i} c) :
    ∃ g : (Fin n → Bool) → Bool, (∀ x, g x = true ↔ ∃ i ∈ idx, f i x = true) ∧
      Synthesis interp (inputs n) {g} (idx.card * c + (idx.card - 1)) := by
  classical
  induction idx using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    rw [hcard]
    by_cases hs : s = ∅
    · subst hs
      refine ⟨f a, ?_, ?_⟩
      · intro x; simp
      · simpa using h a (by simp)
    · have hsne : s.Nonempty := Finset.ne_empty_iff_nonempty.mp hs
      have hsub : ∀ i ∈ s, Synthesis interp (inputs n) {f i} c :=
        fun i hi => h i (Finset.mem_insert_of_mem hi)
      obtain ⟨g, hg, hgS⟩ := ih hsne hsub
      refine ⟨fun x => f a x || g x, ?_, ?_⟩
      · intro x
        rw [Bool.or_eq_true, hg x]
        constructor
        · rintro (h1 | ⟨i, hi, h2⟩)
          · exact ⟨a, by simp, h1⟩
          · exact ⟨i, by simp [hi], h2⟩
        · rintro ⟨i, hi, h2⟩
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact Or.inl h2
          · exact Or.inr ⟨i, hi', h2⟩
      · have hstep := synthesis_or (h a (by simp)) hgS
        have hs1 : s.card + 1 - 1 = s.card := by omega
        have hgoal : c + (s.card * c + (s.card - 1)) + 1
            = (s.card + 1) * c + (s.card + 1 - 1) := by
          rw [hs1]
          have hk : 0 < s.card := Finset.Nonempty.card_pos hsne
          have hk' : s.card - 1 + 1 = s.card := Nat.sub_add_cancel hk
          ring_nf
          omega
        rw [← hgoal]
        exact hstep

/-! ### Circuit complexity -/

/-- The circuit complexity `C(f)` of a Boolean function: the least number of gates in a
monotone circuit with a single output computing `f`, or `⊤` if there is none. -/
noncomputable def complexity {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ∞ :=
  ecomplexity interp (single f)

/-- Upper bounds on complexity from explicit circuits. -/
theorem complexity_le_iff {n : ℕ} {f : (Fin n → Bool) → Bool} {B : ℕ} :
    complexity f ≤ B ↔ ∃ c : Circuit n 1, c.Computes interp (single f) ∧ c.size ≤ B := by
  rw [complexity]
  exact ecomplexity_le_iff

/-- Upper bound from an explicit circuit. -/
theorem complexity_le_of_computes {n : ℕ} {f : (Fin n → Bool) → Bool} (c : Circuit n 1)
    (h : c.Computes interp (single f)) : complexity f ≤ c.size := by
  rw [complexity]
  exact ecomplexity_le_of_computes c h

/-- Lower bounds on complexity bound the size of every computing circuit. -/
theorem le_complexity_iff {n : ℕ} {f : (Fin n → Bool) → Bool} {B : ℕ∞} :
    B ≤ complexity f ↔ ∀ c : Circuit n 1, c.Computes interp (single f) → B ≤ c.size := by
  rw [complexity]
  exact le_ecomplexity_iff

/-! ### Weights and threshold functions -/

/-- The Hamming weight (number of true coordinates) of a Boolean input. -/
def weight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

/-- The monotone threshold function `T_n^k`: true when at least `k` of the `n` inputs are
true. -/
def threshold (n k : ℕ) : (Fin n → Bool) → Bool :=
  fun x => decide (k ≤ weight x)

@[simp] theorem threshold_zero {n : ℕ} (x : Fin n → Bool) : threshold n 0 x = true := by
  simp [threshold]

/-- `T_n^1` is the disjunction of all `n` variables. -/
theorem threshold_one_eq_orFinset {n : ℕ} (x : Fin n → Bool) :
    threshold n 1 x = decide (∃ i, x i = true) := by
  rw [threshold]
  apply decide_eq_decide.mpr
  simp only [weight]
  rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  simp [Finset.Nonempty]

/-- `T_n^2` is true exactly when two distinct coordinates are true. -/
theorem threshold_two_iff {n : ℕ} (x : Fin n → Bool) :
    threshold n 2 x = true ↔ ∃ i j, i ≠ j ∧ x i = true ∧ x j = true := by
  rw [threshold, decide_eq_true_eq, weight]
  have htwo : ∀ c : ℕ, (2 ≤ c ↔ 1 < c) := fun c => by omega
  rw [htwo, Finset.one_lt_card]
  constructor
  · rintro ⟨i, hi, j, hj, hij⟩
    exact ⟨i, j, hij, by simpa using hi, by simpa using hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨i, by simpa using hi, j, by simpa using hj, hij⟩

end ThreshMon


/-!
# The disjunction `T_n^1`: upper bound

The `n`-ary disjunction is computed by a chain of `n - 1` binary `∨` gates.  We obtain this
through the generic synthesis rules: each input is free, the disjunction of a nonempty finite
family costs `|s| - 1` gates, and the whole family of `n` inputs costs `n - 1`.

## Main results

* `ThreshMon.threshold_one_complexity_le`: `C(T_n^1) ≤ n - 1` for `n ≥ 1`.
-/

namespace ThreshMon

open Cslib.Circuits

/-- `T_n^1` is computed by a monotone circuit with at most `n - 1` gates. -/
theorem threshold_one_complexity_le {n : ℕ} (hn : 1 ≤ n) :
    complexity (threshold n 1) ≤ (n - 1 : ℕ) := by
  classical
  -- Each input is available for free, and the inputs are a nonempty family.
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hsyn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Synthesis interp (inputs n) {fun x : Fin n → Bool => x i} 0 :=
    fun i _ => Synthesis.of_mem ⟨i, rfl⟩
  obtain ⟨g, hg, hgS⟩ :=
    ThreshMon.synthesis_orFinset_of_nonempty (Finset.univ : Finset (Fin n)) hne
      (fun i x => x i) 0 hsyn
  -- The synthesized function is `T_n^1`.
  have hgt : g = threshold n 1 := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [hg x, threshold_one_eq_orFinset, decide_eq_true_eq]
    simp
  -- Extract the circuit; its size is at most `n - 1`.
  have hcost : (Finset.univ : Finset (Fin n)).card * 0 +
      ((Finset.univ : Finset (Fin n)).card - 1) = n - 1 := by simp
  rw [hcost] at hgS
  obtain ⟨c, hc, hsize⟩ := Synthesis.exists_circuit hgS
  rw [hgt] at hc
  exact le_trans (complexity_le_of_computes c hc) (by exact_mod_cast hsize)

end ThreshMon


/-!
# A linear-size circuit for `T_n^2`

We build the threshold-two function `T_n^2` ("at least two inputs are true") by a sequential
construction.  Scanning the variables left to right we maintain two values:

* `orPrefix k`  — whether one of the first `k` variables is true;
* `twoPrefix k` — whether two distinct ones among the first `k` variables are true.

Adding variable `k` updates them by
`orPrefix (k+1) = orPrefix k ∨ x_k` and
`twoPrefix (k+1) = twoPrefix k ∨ (orPrefix k ∧ x_k)`,
which costs one and two gates respectively.  With the two-gate base case for `k = 2` this
gives `3n - 4` gates.

## Main results

* `ThreshMon.threshold_two_complexity_le`: `C(T_n^2) ≤ 3n - 4` for `n ≥ 2`.
-/

namespace ThreshMon

open Cslib.Circuits

/-- `orPrefix k x` is true when some variable among the first `k` is true. -/
def orPrefix {n : ℕ} (k : ℕ) (x : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, i.val < k ∧ x i = true)

/-- `twoPrefix k x` is true when two distinct variables among the first `k` are true. -/
def twoPrefix {n : ℕ} (k : ℕ) (x : Fin n → Bool) : Bool :=
  decide (∃ i j : Fin n, i.val < k ∧ j.val < k ∧ i ≠ j ∧ x i = true ∧ x j = true)

variable {n : ℕ}

/-- The projection of a variable is available for free. -/
theorem synthesis_proj (i : Fin n) :
    Synthesis interp (inputs n) {fun x : Fin n → Bool => x i} 0 :=
  Synthesis.of_mem ⟨i, rfl⟩

/-- Updating `orPrefix` costs one disjunction. -/
theorem orPrefix_succ {k : ℕ} (hk : k < n) :
    orPrefix (k + 1) = fun x : Fin n → Bool => (orPrefix k x || x ⟨k, hk⟩) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [orPrefix, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hx⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact Or.inl ⟨i, hi', hx⟩
    · exact Or.inr hx
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hx⟩

/-- Updating `twoPrefix` costs a conjunction and a disjunction. -/
theorem twoPrefix_succ {k : ℕ} (hk : k < n) :
    twoPrefix (k + 1) =
      fun x : Fin n → Bool => (twoPrefix k x || (orPrefix k x && x ⟨k, hk⟩)) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [twoPrefix, orPrefix, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, hi, hj, hij, hxi, hxj⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi''
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj''
      · exact Or.inl ⟨i, j, hi', hj', hij, hxi, hxj⟩
      · have hjk : j = ⟨k, hk⟩ := Fin.ext (by simpa using hj'')
        exact Or.inr ⟨⟨i, hi', hxi⟩, by rw [← hjk]; exact hxj⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj''
      · have hik : i = ⟨k, hk⟩ := Fin.ext (by simpa using hi'')
        refine Or.inr ⟨⟨j, hj', hxj⟩, ?_⟩
        rw [← hik]; exact hxi
      · have hik : i = ⟨k, hk⟩ := Fin.ext (by simpa using hi'')
        have hjk : j = ⟨k, hk⟩ := Fin.ext (by simpa using hj'')
        exact absurd (hik.trans hjk.symm) hij
  · rintro (⟨i, j, hi, hj, hij, hxi, hxj⟩ | ⟨⟨i, hi, hxi⟩, hxj⟩)
    · exact ⟨i, j, Nat.lt_succ_of_lt hi, Nat.lt_succ_of_lt hj, hij, hxi, hxj⟩
    · refine ⟨i, ⟨k, hk⟩, Nat.lt_succ_of_lt hi, Nat.lt_succ_self k, ?_, hxi, hxj⟩
      intro h
      have hv : (i : ℕ) = k := congrArg Fin.val h
      omega

/-- Synthesising both prefix values costs `3k - 4` gates, for `2 ≤ k ≤ n`. -/
theorem prefix_synthesis_le {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    Synthesis interp (inputs n) {orPrefix (n := n) k, twoPrefix (n := n) k} (3 * k - 4) := by
  induction k, hk2 using Nat.le_induction with
  | base =>
    -- `orPrefix 2 = x₀ ∨ x₁` and `twoPrefix 2 = x₀ ∧ x₁`, costing one gate each.
    have h0 : Synthesis interp (inputs n) {fun x : Fin n → Bool => x ⟨0, by omega⟩} 0 :=
      synthesis_proj ⟨0, by omega⟩
    have h1 : Synthesis interp (inputs n) {fun x : Fin n → Bool => x ⟨1, by omega⟩} 0 :=
      synthesis_proj ⟨1, by omega⟩
    have hor : Synthesis interp (inputs n)
        {fun x : Fin n → Bool => x ⟨0, by omega⟩ || x ⟨1, by omega⟩} 1 := by
      simpa using synthesis_or h0 h1
    have hand : Synthesis interp (inputs n)
        {fun x : Fin n → Bool => x ⟨0, by omega⟩ && x ⟨1, by omega⟩} 1 := by
      simpa using synthesis_and h0 h1
    have hu := hor.union hand
    have e1 : orPrefix (n := n) 2 = fun x : Fin n → Bool => x ⟨0, by omega⟩ || x ⟨1, by omega⟩ := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [orPrefix, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi, hx⟩
        rcases i with ⟨iv, hv⟩
        simp only at hi
        interval_cases iv
        · exact Or.inl hx
        · exact Or.inr hx
      · rintro (hx | hx)
        · exact ⟨⟨0, by omega⟩, by simp, hx⟩
        · exact ⟨⟨1, by omega⟩, by simp, hx⟩
    have e2 : twoPrefix (n := n) 2 = fun x : Fin n → Bool => x ⟨0, by omega⟩ && x ⟨1, by omega⟩ := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [twoPrefix, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨i, j, hi, hj, hij, hxi, hxj⟩
        have hi2 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
          rcases i with ⟨iv, hv⟩
          simp only [Fin.mk.injEq]
          interval_cases iv <;> simp
        have hj2 : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
          rcases j with ⟨jv, hv⟩
          simp only [Fin.mk.injEq]
          interval_cases jv <;> simp
        rcases hi2 with hi0 | hi1 <;> rcases hj2 with hj0 | hj1
        · exact absurd (hi0.trans hj0.symm) hij
        · rw [hi0] at hxi; rw [hj1] at hxj; exact ⟨hxi, hxj⟩
        · rw [hi1] at hxi; rw [hj0] at hxj; exact ⟨hxj, hxi⟩
        · exact absurd (hi1.trans hj1.symm) hij
      · rintro ⟨hxi, hxj⟩
        exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, by simp, by simp, hxi, hxj⟩
    rw [e1, e2]
    have hu' : Synthesis interp (inputs n)
        {fun x : Fin n → Bool => x ⟨0, by omega⟩ || x ⟨1, by omega⟩,
         fun x : Fin n → Bool => x ⟨0, by omega⟩ && x ⟨1, by omega⟩} 2 := by
      simpa [Set.union_comm] using hu
    simpa using hu'
  | succ k hk2 ih =>
    have hklt : k < n := by omega
    have hksyn : Synthesis interp (inputs n) {orPrefix (n := n) k, twoPrefix (n := n) k}
        (3 * k - 4) := ih (by omega)
    -- Add the three gates, using the two prefix values already available.
    have step : Synthesis interp (inputs n ∪ {orPrefix (n := n) k, twoPrefix (n := n) k})
        {orPrefix (n := n) (k + 1), twoPrefix (n := n) (k + 1)} 3 := by
      have horMem : orPrefix (n := n) k ∈
          (inputs n ∪ {orPrefix (n := n) k, twoPrefix (n := n) k} :
            Set ((Fin n → Bool) → Bool)) := Set.mem_union_right _ (by simp)
      have hxMem : (fun x : Fin n → Bool => x ⟨k, hklt⟩) ∈
          (inputs n ∪ {orPrefix (n := n) k, twoPrefix (n := n) k} :
            Set ((Fin n → Bool) → Bool)) :=
        Set.mem_union_left _ ⟨⟨k, hklt⟩, rfl⟩
      have horAvail : Synthesis interp
          (inputs n ∪ {orPrefix (n := n) k, twoPrefix (n := n) k})
          {orPrefix (n := n) k} 0 := Synthesis.of_mem horMem
      have hxAvail : Synthesis interp
          (inputs n ∪ {orPrefix (n := n) k, twoPrefix (n := n) k})
          {fun x : Fin n → Bool => x ⟨k, hklt⟩} 0 := Synthesis.of_mem hxMem
      have horNext : Synthesis interp
          (inputs n ∪ {orPrefix (n := n) k, twoPrefix (n := n) k})
          {orPrefix (n := n) (k + 1)} 1 := by
        rw [orPrefix_succ hklt]
        simpa using synthesis_or horAvail hxAvail
      have htwoNext : Synthesis interp
          (inputs n ∪ {orPrefix (n := n) k, twoPrefix (n := n) k})
          {twoPrefix (n := n) (k + 1)} 2 := by
        rw [twoPrefix_succ hklt]
        have hand : Synthesis interp
            (inputs n ∪ {orPrefix (n := n) k, twoPrefix (n := n) k})
            {fun x : Fin n → Bool => orPrefix (n := n) k x && x ⟨k, hklt⟩} 1 := by
          simpa using synthesis_and horAvail hxAvail
        have htwoMem : twoPrefix (n := n) k ∈
            (inputs n ∪ {orPrefix (n := n) k, twoPrefix (n := n) k} :
              Set ((Fin n → Bool) → Bool)) := Set.mem_union_right _ (by simp)
        have htwoAvail : Synthesis interp
            (inputs n ∪ {orPrefix (n := n) k, twoPrefix (n := n) k})
            {twoPrefix (n := n) k} 0 := Synthesis.of_mem htwoMem
        have := synthesis_or htwoAvail hand
        simpa using this
      have hu := horNext.union htwoNext
      have key : ({orPrefix (n := n) (k + 1)} ∪ {twoPrefix (n := n) (k + 1)} :
          Set ((Fin n → Bool) → Bool))
          = {orPrefix (n := n) (k + 1), twoPrefix (n := n) (k + 1)} := by
        rw [Set.singleton_union]
      rw [key] at hu
      exact hu
    have := hksyn.trans step
    rwa [show 3 * k - 4 + 3 = 3 * (k + 1) - 4 by omega] at this

/-- `T_n^2` agrees with `twoPrefix n` for `n ≥ 2`. -/
theorem threshold_two_eq_twoPrefix {n : ℕ} :
    threshold n 2 = twoPrefix (n := n) n := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [threshold_two_iff]
  simp only [twoPrefix, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨i, j, i.isLt, j.isLt, hij, hi, hj⟩
  · rintro ⟨i, j, _, _, hij, hi, hj⟩
    exact ⟨i, j, hij, hi, hj⟩

/-- The two prefix values are synthesizable with `3n - 4` gates. -/
theorem threshold_two_synthesis {n : ℕ} (hn : 2 ≤ n) :
    Synthesis interp (inputs n) {twoPrefix (n := n) n} (3 * n - 4) := by
  have hboth := prefix_synthesis_le hn n hn (le_refl n)
  exact hboth.mono Set.Subset.rfl (by
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    rw [hf]
    exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton _))) le_rfl

/-- A linear-size monotone circuit computes `T_n^2`. -/
theorem threshold_two_complexity_le {n : ℕ} (hn : 2 ≤ n) :
    complexity (threshold n 2) ≤ (3 * n - 4 : ℕ) := by
  obtain ⟨c, hc, hsize⟩ := Synthesis.exists_circuit (threshold_two_synthesis hn)
  have hc' : c.Computes interp (single (threshold n 2)) := by
    rwa [threshold_two_eq_twoPrefix]
  exact le_trans (complexity_le_of_computes c hc') (by exact_mod_cast hsize)

end ThreshMon


/-!
# The grid decomposition of `T_n^2`

Fix a positive column count `q` and put `p = (n + q - 1) / q`, the ceiling of `n / q`, so that
`p * q ≥ n`.  Numbering the variables `x_k` (`k < n`) by row `k / q` and column `k % q` embeds
them into a `p × q` grid.  Let

* `rowOr x r` be true when some variable in row `r` is true (`r < p`);
* `colOr x c` be true when some variable in column `c` is true (`c < q`).

Then a Boolean input has at least two true coordinates if and only if two distinct rows each
contain a true variable or two distinct columns each do:

  `T_n^2 x = (T_p^2 (rowOr x)) || (T_q^2 (colOr x))`.

This is the factorisation used in `AI_thresh.tex` to prove `C(T_n^2) ≤ 2n + O(√n)`.
-/

namespace ThreshMon

open Cslib.Circuits

variable {n : ℕ}

/-- Number of grid rows, `⌈n / q⌉` for a positive column count `q`. -/
def numRows (n q : ℕ) : ℕ := (n + q - 1) / q

/-- The grid row of variable `k`. -/
def rowOf (q : ℕ) (hq : 0 < q) (k : Fin n) : Fin (numRows n q) :=
  ⟨k.val / q, by
    unfold numRows
    rw [Nat.div_lt_iff_lt_mul hq]
    have hk : k.val ≤ n - 1 := by omega
    have hmod : (n + q - 1) % q < q := Nat.mod_lt _ hq
    have hdec : q * ((n + q - 1) / q) + (n + q - 1) % q = n + q - 1 := Nat.div_add_mod _ _
    have hcomm : q * ((n + q - 1) / q) = (n + q - 1) / q * q := Nat.mul_comm _ _
    omega⟩

/-- The grid column of variable `k`. -/
def colOf (q : ℕ) (hq : 0 < q) (k : Fin n) : Fin q :=
  ⟨k.val % q, Nat.mod_lt _ hq⟩

/-- `rowOr x r` is the disjunction of the variables lying in row `r`. -/
def rowOr (q : ℕ) (hq : 0 < q) (x : Fin n → Bool) (r : Fin (numRows n q)) : Bool :=
  decide (∃ k : Fin n, rowOf (n := n) q hq k = r ∧ x k = true)

/-- `colOr x c` is the disjunction of the variables lying in column `c`. -/
def colOr (q : ℕ) (hq : 0 < q) (x : Fin n → Bool) (c : Fin q) : Bool :=
  decide (∃ k : Fin n, colOf (n := n) q hq k = c ∧ x k = true)


/-! ### Unpacking the row and column disjunctions -/

theorem rowOr_eq_true_iff (q : ℕ) (hq : 0 < q) (x : Fin n → Bool) (r : Fin (numRows n q)) :
    rowOr (n := n) q hq x r = true ↔ ∃ k : Fin n, k.val / q = r.val ∧ x k = true := by
  simp only [rowOr, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, hx⟩
    exact ⟨k, by rw [← hk]; rfl, hx⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨k, Fin.ext hk, hx⟩

theorem colOr_eq_true_iff (q : ℕ) (hq : 0 < q) (x : Fin n → Bool) (c : Fin q) :
    colOr (n := n) q hq x c = true ↔ ∃ k : Fin n, k.val % q = c.val ∧ x k = true := by
  simp only [colOr, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, hx⟩
    exact ⟨k, by rw [← hk]; rfl, hx⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨k, Fin.ext hk, hx⟩

/-- `a = b` when `a` and `b` have the same quotient and remainder on division by `q > 0`. -/
theorem eq_of_div_eq_of_mod_eq (q : ℕ) {a b : ℕ} (hd : a / q = b / q) (hm : a % q = b % q) :
    a = b := by
  have ha := Nat.div_add_mod a q
  have hb := Nat.div_add_mod b q
  rw [hd, hm] at ha
  omega

/-- Forward half of the grid factorisation: two true coordinates are witnessed either by two
distinct rows or by two distinct columns. -/
theorem threshold_two_imp_rowOr_colOr (q : ℕ) (hq : 0 < q) (x : Fin n → Bool)
    (h2 : threshold n 2 x = true) :
    threshold (numRows n q) 2 (rowOr (n := n) q hq x) = true ∨
      threshold q 2 (colOr (n := n) q hq x) = true := by
  obtain ⟨i, j, hij, hi, hj⟩ := (threshold_two_iff x).mp h2
  by_cases hrow : i.val / q = j.val / q
  · right
    rw [threshold_two_iff]
    refine ⟨colOf q hq i, colOf q hq j, ?_, ?_, ?_⟩
    · intro h
      apply hij; apply Fin.ext; apply eq_of_div_eq_of_mod_eq q hrow
      have hv := congrArg Fin.val h
      simpa [colOf] using hv
    · rw [colOr_eq_true_iff]; exact ⟨i, rfl, hi⟩
    · rw [colOr_eq_true_iff]; exact ⟨j, rfl, hj⟩
  · left
    rw [threshold_two_iff]
    refine ⟨rowOf q hq i, rowOf q hq j, ?_, ?_, ?_⟩
    · intro h; exact hrow (congrArg Fin.val h)
    · rw [rowOr_eq_true_iff]; exact ⟨i, rfl, hi⟩
    · rw [rowOr_eq_true_iff]; exact ⟨j, rfl, hj⟩

/-- Reverse half of the grid factorisation. -/
theorem rowOr_colOr_imp_threshold_two (q : ℕ) (hq : 0 < q) (x : Fin n → Bool)
    (h : threshold (numRows n q) 2 (rowOr (n := n) q hq x) = true ∨
         threshold q 2 (colOr (n := n) q hq x) = true) :
    threshold n 2 x = true := by
  rw [threshold_two_iff]
  rcases h with h | h
  · obtain ⟨r1, r2, hr, h1, h2⟩ := (threshold_two_iff _).mp h
    rw [rowOr_eq_true_iff] at h1 h2
    obtain ⟨i, hi, hxi⟩ := h1
    obtain ⟨j, hj, hxj⟩ := h2
    refine ⟨i, j, ?_, hxi, hxj⟩
    intro hij
    apply hr
    exact Fin.ext (by rw [← hi, ← hj, congrArg Fin.val hij])
  · obtain ⟨c1, c2, hc, h1, h2⟩ := (threshold_two_iff _).mp h
    rw [colOr_eq_true_iff] at h1 h2
    obtain ⟨i, hi, hxi⟩ := h1
    obtain ⟨j, hj, hxj⟩ := h2
    refine ⟨i, j, ?_, hxi, hxj⟩
    intro hij
    apply hc
    exact Fin.ext (by rw [← hi, ← hj, congrArg Fin.val hij])

/-- The grid factorisation of `T_n^2`: the threshold-two function equals the disjunction of the
threshold-two functions on rows and on columns. -/
theorem threshold_two_factor (q : ℕ) (hq : 0 < q) (x : Fin n → Bool) :
    threshold n 2 x =
      (threshold (numRows n q) 2 (rowOr (n := n) q hq x) ||
       threshold q 2 (colOr (n := n) q hq x)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true]
  exact ⟨threshold_two_imp_rowOr_colOr q hq x, rowOr_colOr_imp_threshold_two q hq x⟩

/-- The number of variables in a single grid row is at most `q`. -/
theorem row_size_le (q r : ℕ) (hq : 0 < q) :
    ((Finset.univ.filter (fun k : Fin n => k.val / q = r)).card) ≤ q := by
  let f : Fin n → Fin q := fun k => ⟨k.val % q, Nat.mod_lt _ hq⟩
  have hinj : Set.InjOn f ↑(Finset.univ.filter (fun k : Fin n => k.val / q = r)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at ha hb
    have hv : a.val % q = b.val % q := congrArg Fin.val hab
    apply Fin.ext
    apply eq_of_div_eq_of_mod_eq q (by rw [ha, hb])
    exact hv
  have hcard : (Finset.image f (Finset.univ.filter (fun k : Fin n => k.val / q = r))).card
      = (Finset.univ.filter (fun k : Fin n => k.val / q = r)).card :=
    Finset.card_image_of_injOn hinj
  rw [← hcard]
  calc (Finset.image f (Finset.univ.filter (fun k : Fin n => k.val / q = r))).card
      ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = q := by simp

/-- The number of variables in a single grid column is at most `numRows n q`. -/
theorem col_size_le (q c : ℕ) (hq : 0 < q) :
    ((Finset.univ.filter (fun k : Fin n => k.val % q = c)).card) ≤ numRows n q := by
  let f : Fin n → Fin (numRows n q) := rowOf (n := n) q hq
  have hinj : Set.InjOn f ↑(Finset.univ.filter (fun k : Fin n => k.val % q = c)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at ha hb
    have hv : a.val / q = b.val / q := congrArg Fin.val hab
    apply Fin.ext
    apply eq_of_div_eq_of_mod_eq q hv
    rw [ha, hb]
  have hcard : (Finset.image f (Finset.univ.filter (fun k : Fin n => k.val % q = c))).card
      = (Finset.univ.filter (fun k : Fin n => k.val % q = c)).card :=
    Finset.card_image_of_injOn hinj
  rw [← hcard]
  calc (Finset.image f (Finset.univ.filter (fun k : Fin n => k.val % q = c))).card
      ≤ (Finset.univ : Finset (Fin (numRows n q))).card := Finset.card_le_card (Finset.subset_univ _)
    _ = numRows n q := by simp

theorem row_nonempty (q r : ℕ) (hq : 0 < q) (hr : r < numRows n q) : r * q < n := by
  unfold numRows at hr
  by_contra h; push Not at h
  have h1 : (n + q - 1) / q ≤ r := by rw [Nat.div_le_iff_le_mul hq]; omega
  omega

/-- The disjunction of a single grid row costs at most `q - 1` gates. -/
theorem rowOr_synthesis (q : ℕ) (hq : 0 < q) (r : Fin (numRows n q)) :
    Synthesis interp (inputs n) {fun x => rowOr (n := n) q hq x r} (q - 1) := by
  classical
  set S := Finset.univ.filter (fun k : Fin n => k.val / q = r.val) with hS
  have hSne : S.Nonempty := by
    have hrq := row_nonempty q r.val hq r.isLt
    refine ⟨⟨r.val * q, hrq⟩, ?_⟩
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.mul_comm]; exact Nat.mul_div_cancel_left _ hq
  have hsyn : ∀ k ∈ S, Synthesis interp (inputs n) {fun x : Fin n → Bool => x k} 0 :=
    fun k _ => Synthesis.of_mem ⟨k, rfl⟩
  obtain ⟨g, hg, hgS⟩ := synthesis_orFinset_of_nonempty S hSne (fun k x => x k) 0 hsyn
  have hg_eq : g = fun x => rowOr (n := n) q hq x r := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [hg x, rowOr_eq_true_iff]
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hg_eq] at hgS
  have hc : S.card * 0 + (S.card - 1) ≤ q - 1 := by
    have h1 : S.card ≤ q := by
      have := row_size_le (n := n) q r.val hq; rwa [← hS] at this
    have h2 : 0 < S.card := Finset.Nonempty.card_pos hSne
    omega
  exact hgS.mono Set.Subset.rfl (by simp) hc

/-- The disjunction of a single grid column costs at most `numRows n q - 1` gates, provided the
column is nonempty (`q ≤ n`). -/
theorem colOr_synthesis (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) (c : Fin q) :
    Synthesis interp (inputs n) {fun x => colOr (n := n) q hq x c} (numRows n q - 1) := by
  classical
  set S := Finset.univ.filter (fun k : Fin n => k.val % q = c.val) with hS
  have hSne : S.Nonempty := by
    refine ⟨⟨c.val, by omega⟩, ?_⟩
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.mod_eq_of_lt c.isLt
  have hsyn : ∀ k ∈ S, Synthesis interp (inputs n) {fun x : Fin n → Bool => x k} 0 :=
    fun k _ => Synthesis.of_mem ⟨k, rfl⟩
  obtain ⟨g, hg, hgS⟩ := synthesis_orFinset_of_nonempty S hSne (fun k x => x k) 0 hsyn
  have hg_eq : g = fun x => colOr (n := n) q hq x c := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [hg x, colOr_eq_true_iff]
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hg_eq] at hgS
  have hc : S.card * 0 + (S.card - 1) ≤ numRows n q - 1 := by
    have h1 : S.card ≤ numRows n q := by
      have := col_size_le (n := n) q c.val hq; rwa [← hS] at this
    have h2 : 0 < S.card := Finset.Nonempty.card_pos hSne
    omega
  exact hgS.mono Set.Subset.rfl (by simp) hc


theorem rowFamily_synthesis (q : ℕ) (hq : 0 < q) :
    Synthesis interp (inputs n)
      (Set.range (fun r : Fin (numRows n q) => fun x => rowOr (n := n) q hq x r))
      ((numRows n q) * (q - 1)) := by
  have h := Synthesis.family (I := interp) (s := inputs n)
    (fun (r : Fin (numRows n q)) => fun x => rowOr (n := n) q hq x r)
    (fun _ => q - 1) (fun r => rowOr_synthesis q hq r)
  simpa using h

theorem colFamily_synthesis (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) :
    Synthesis interp (inputs n)
      (Set.range (fun c : Fin q => fun x => colOr (n := n) q hq x c))
      (q * (numRows n q - 1)) := by
  have h := Synthesis.family (I := interp) (s := inputs n)
    (fun (c : Fin q) => fun x => colOr (n := n) q hq x c)
    (fun _ => numRows n q - 1) (fun c => colOr_synthesis q hq hqn c)
  simpa using h

/-- The vector of all row and column disjunctions of a grid decomposition. -/
def gridVec (q : ℕ) (hq : 0 < q) (x : Fin n → Bool) : Fin (numRows n q + q) → Bool :=
  Fin.append (fun r => rowOr (n := n) q hq x r) (fun c => colOr (n := n) q hq x c)

/-- The outer function of the grid decomposition: threshold-two on the row vector, disjoined with
threshold-two on the column vector. -/
def gridFun (q : ℕ) (y : Fin (numRows n q + q) → Bool) : Bool :=
  (threshold (numRows n q) 2 (fun r => y (Fin.castAdd q r))) ||
  (threshold q 2 (fun c => y (Fin.natAdd (numRows n q) c)))

/-- `gridFun` of the grid vector recovers `T_n^2`. -/
theorem gridFun_gridVec (q : ℕ) (hq : 0 < q) (x : Fin n → Bool) :
    gridFun (n := n) q (gridVec (n := n) q hq x) = threshold n 2 x := by
  unfold gridFun gridVec
  simp only [Fin.append_left, Fin.append_right]
  rw [← threshold_two_factor (n := n) q hq x]

/-! ### Circuit composition for the grid factorisation -/

/-- A single binary disjunction gate has complexity at most one. -/
theorem or2_ecomplexity :
    ecomplexity interp (single (fun z : Fin 2 → Bool => z 0 || z 1)) ≤ 1 := by
  have hsyn : Synthesis interp (inputs 2) {fun z : Fin 2 → Bool => z 0 || z 1} 1 := by
    have h0 : Synthesis interp (inputs 2) {fun z : Fin 2 → Bool => z 0} 0 := Synthesis.of_mem ⟨0, rfl⟩
    have h1 : Synthesis interp (inputs 2) {fun z : Fin 2 → Bool => z 1} 0 := Synthesis.of_mem ⟨1, rfl⟩
    exact synthesis_or h0 h1
  obtain ⟨c, hc, hsize⟩ := Synthesis.exists_circuit hsyn
  exact (ecomplexity_le_of_computes c hc).trans (by exact_mod_cast hsize)

/-- The single-output version of the two row/column threshold values fed to one disjunction. -/
def preGrid (q : ℕ) (y : Fin (numRows n q + q) → Bool) : Fin 2 → Bool :=
  Fin.append (fun _ : Fin 1 => threshold (numRows n q) 2 (fun r => y (Fin.castAdd q r)))
             (fun _ : Fin 1 => threshold q 2 (fun c => y (Fin.natAdd (numRows n q) c)))

theorem rowPart_single_ecomplexity (q : ℕ) :
    ecomplexity interp (fun y : Fin (numRows n q + q) → Bool =>
        fun _ : Fin 1 => threshold (numRows n q) 2 (fun r => y (Fin.castAdd q r)))
      ≤ ecomplexity interp (single (threshold (numRows n q) 2)) := by
  have hcomp := ecomplexity_comp_le (I := interp)
    (f := fun y : Fin (numRows n q + q) → Bool => fun r : Fin (numRows n q) => y (Fin.castAdd q r))
    (g := single (threshold (numRows n q) 2))
  have hf : ecomplexity interp (fun y : Fin (numRows n q + q) → Bool => fun r : Fin (numRows n q) => y (Fin.castAdd q r)) = 0 := by
    have h := ecomplexity_wiring (I := interp) (select := fun r : Fin (numRows n q) => Fin.castAdd q r)
    convert h using 2; funext y r; rfl
  rw [hf, zero_add] at hcomp
  convert hcomp using 2; funext y i; rfl

theorem colPart_single_ecomplexity (q : ℕ) :
    ecomplexity interp (fun y : Fin (numRows n q + q) → Bool =>
        fun _ : Fin 1 => threshold q 2 (fun c => y (Fin.natAdd (numRows n q) c)))
      ≤ ecomplexity interp (single (threshold q 2)) := by
  have hcomp := ecomplexity_comp_le (I := interp)
    (f := fun y : Fin (numRows n q + q) → Bool => fun c : Fin q => y (Fin.natAdd (numRows n q) c))
    (g := single (threshold q 2))
  have hf : ecomplexity interp (fun y : Fin (numRows n q + q) → Bool => fun c : Fin q => y (Fin.natAdd (numRows n q) c)) = 0 := by
    have h := ecomplexity_wiring (I := interp) (select := fun c : Fin q => Fin.natAdd (numRows n q) c)
    convert h using 2; funext y c; rfl
  rw [hf, zero_add] at hcomp
  convert hcomp using 2; funext y i; rfl

theorem preGrid_ecomplexity (q : ℕ) :
    ecomplexity interp (preGrid (n := n) q) ≤
      ecomplexity interp (single (threshold (numRows n q) 2)) +
      ecomplexity interp (single (threshold q 2)) := by
  have h := ecomplexity_append_le (I := interp)
    (f := fun y : Fin (numRows n q + q) → Bool => fun _ : Fin 1 => threshold (numRows n q) 2 (fun r => y (Fin.castAdd q r)))
    (g := fun y : Fin (numRows n q + q) → Bool => fun _ : Fin 1 => threshold q 2 (fun c => y (Fin.natAdd (numRows n q) c)))
  exact h.trans (add_le_add (rowPart_single_ecomplexity q) (colPart_single_ecomplexity q))

/-- The outer function is a single disjunction of the two threshold values. -/
theorem single_gridFun_eq (q : ℕ) :
    single (gridFun (n := n) q) =
      single (fun z : Fin 2 → Bool => z 0 || z 1) ∘ preGrid (n := n) q := by
  funext y i
  simp only [single_apply, Function.comp_apply, gridFun, preGrid]
  congr 2

theorem gridFun_ecomplexity (q : ℕ) :
    ecomplexity interp (single (gridFun (n := n) q)) ≤
      ecomplexity interp (single (threshold (numRows n q) 2)) +
      ecomplexity interp (single (threshold q 2)) + 1 := by
  have hcomp := ecomplexity_comp_le (I := interp)
    (f := preGrid (n := n) q)
    (g := single (fun z : Fin 2 → Bool => z 0 || z 1))
  rw [← single_gridFun_eq] at hcomp
  calc ecomplexity interp (single (gridFun (n := n) q))
      ≤ ecomplexity interp (preGrid (n := n) q) + ecomplexity interp (single (fun z : Fin 2 → Bool => z 0 || z 1)) := hcomp
    _ ≤ _ := add_le_add (preGrid_ecomplexity (n := n) q) or2_ecomplexity

/-- The grid vector is computed with `numRows * (q-1) + q * (numRows-1)` gates. -/
theorem gridVec_ecomplexity (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) :
    ecomplexity interp (fun x : Fin n → Bool => gridVec (n := n) q hq x)
      ≤ ((numRows n q) * (q - 1) + q * (numRows n q - 1) : ℕ) := by
  have hr : ecomplexity interp (fun x : Fin n → Bool => fun r : Fin (numRows n q) => rowOr (n := n) q hq x r)
      ≤ ((numRows n q) * (q - 1) : ℕ) := by
    obtain ⟨c, hc, hsize⟩ := Synthesis.exists_circuit_outputs (f := fun r x => rowOr (n := n) q hq x r)
      (rowFamily_synthesis (n := n) q hq)
    exact (ecomplexity_le_of_computes c hc).trans (by exact_mod_cast hsize)
  have hcol : ecomplexity interp (fun x : Fin n → Bool => fun c : Fin q => colOr (n := n) q hq x c)
      ≤ (q * (numRows n q - 1) : ℕ) := by
    obtain ⟨c, hc, hsize⟩ := Synthesis.exists_circuit_outputs (f := fun c x => colOr (n := n) q hq x c)
      (colFamily_synthesis (n := n) q hq hqn)
    exact (ecomplexity_le_of_computes c hc).trans (by exact_mod_cast hsize)
  have h := ecomplexity_append_le (I := interp)
    (f := fun x : Fin n → Bool => fun r : Fin (numRows n q) => rowOr (n := n) q hq x r)
    (g := fun x : Fin n → Bool => fun c : Fin q => colOr (n := n) q hq x c)
  refine h.trans ?_
  exact add_le_add hr hcol

/-- `T_n^2` is the composition of the grid function with the grid vector. -/
theorem single_threshold_two_eq_comp (q : ℕ) (hq : 0 < q) :
    single (threshold n 2) = single (gridFun (n := n) q) ∘ gridVec (n := n) q hq := by
  funext x i
  simp only [single_apply, Function.comp_apply]
  rw [gridFun_gridVec]

/-- The grid decomposition bound for the complexity of `T_n^2`. -/
theorem threshold_two_complexity_le_grid (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) :
    complexity (threshold n 2) ≤
      (↑((numRows n q) * (q - 1) + q * (numRows n q - 1)) +
       (ecomplexity interp (single (threshold (numRows n q) 2)) +
        ecomplexity interp (single (threshold q 2)) + 1) : ℕ∞) := by
  have hcomp := ecomplexity_comp_le (I := interp)
    (f := gridVec (n := n) q hq)
    (g := single (gridFun (n := n) q))
  rw [← single_threshold_two_eq_comp q hq] at hcomp
  rw [show complexity (threshold n 2) = ecomplexity interp (single (threshold n 2)) from rfl]
  refine hcomp.trans ?_
  have h1 := gridVec_ecomplexity (n := n) q hq hqn
  have h2 := gridFun_ecomplexity (n := n) q
  calc ecomplexity interp (gridVec (n := n) q hq) + ecomplexity interp (single (gridFun (n := n) q))
      ≤ _ := add_le_add h1 h2

end ThreshMon


namespace ThreshMon
open Cslib.Circuits

/-! ### Boolean-order helpers -/

/-- Characterisation of the Boolean order: `a ≤ b` iff truth of `a` implies truth of `b`. -/
theorem bool_le_iff (a b : Bool) : a ≤ b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp

/-- In the Boolean order, `true` is above everything only at `true`. -/
theorem bool_le_true {b : Bool} (h : true ≤ b) : b = true :=
  (bool_le_iff true b).mp h rfl

end ThreshMon

/-!
# OR-linear circuits and the transposition principle

Section 3 of Sergeev's paper introduces *linear* circuits over the basis `{∨}`.  A linear circuit
computes a Boolean operator given by a `{0,1}`-matrix `A` (size `m × n`): output `i` is the
disjunction `⋁_j A i j · x_j` of the input variables selected by row `i`.  We write `C⁺(A)` for
the minimal number of `∨`-gates (non-input vertices) needed.

This file formalises linear `{∨}`-circuits as unbounded fan-in acyclic circuits with predecessor
lists, and proves the **transposition principle** (equation (8) of the paper):

  for a Boolean matrix with no zero row and no zero column,
  `C⁺(Aᵀ) = C⁺(A) + m − n`.

## Semantics

Over the basis `{∨}` there are *no multiplicities*: a gate is the disjunction of its predecessors,
so a coordinate is true at a vertex iff **some** directed path reaches it from the corresponding
input.  This is the Boolean (`∨`) analogue of the integer "number of paths" used in the additive
development: an entry `A i j` is `true` iff there is a directed path from input `j` to the vertex
representing row `i`.

## Strategy

The proof follows the integer-addition development word for word; only the path *count* is
replaced by path *existence*.  Given a circuit `C` computing `A`:

* witness a vertex `ρ i` for every row `A i` (no zero rows);
* take the cone `K` of vertices that can reach some `ρ i` (all inputs lie in `K`, since `A` has no
  zero columns);
* reverse the edges inside `K`, add one fresh input per row attached to its witness, and relabel so
  edges point forward — the *transposed circuit* `D`;
* in `D`, input `i` reaches the vertex formerly known as input `j` exactly when `j` reaches `ρ i`
  in `C`, i.e. exactly when `A i j` is true.  Thus `D` computes `Aᵀ`.

Edge counting gives `C⁺(Aᵀ) + n ≤ C⁺(A) + m`, and applying it to `A` and `Aᵀ` yields equality.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open scoped BigOperators

namespace ThreshMon
namespace Lin

/-- A `{0,1}` Boolean matrix represented as `Fin m → Fin n → Bool`. -/
abbrev BMat (m n : ℕ) := Fin m → Fin n → Bool

/-! ### Linear `{∨}`-circuits -/

/-- An unbounded fan-in OR-circuit.  Vertices are `Fin N`; the first `n` are inputs; every
non-input vertex carries a list of incoming edges (parallel edges are allowed).  Acyclicity is
enforced by orienting every edge from a lower- to a higher-indexed vertex, and the circuit is
*reduced* (every non-input vertex has at least one incoming edge). -/
structure Circuit (n : ℕ) where
  /-- total number of vertices -/
  N : ℕ
  /-- there are at least the `n` input vertices -/
  hN : n ≤ N
  /-- incoming edges of every non-input vertex -/
  preds : Fin (N - n) → List (Fin N)
  /-- acyclicity: every edge points forward -/
  acyclic : ∀ (t : Fin (N - n)) (u : Fin N), u ∈ preds t → u.1 < n + t.1
  /-- no junk vertices -/
  reduced : ∀ t : Fin (N - n), 0 < (preds t).length

namespace Circuit

variable {n : ℕ}

/-- The vertex index of the `t`-th non-input vertex. -/
def idx (C : Circuit n) (t : Fin (C.N - n)) : Fin C.N :=
  ⟨n + t.1, by have := t.2; omega⟩

theorem idx_val (C : Circuit n) (t : Fin (C.N - n)) : (C.idx t).1 = n + t.1 := rfl

theorem idx_inj (C : Circuit n) : Function.Injective C.idx := by
  intro t t' h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [idx, Fin.val_mk] at this
  omega

/-- The non-input index of a (non-input) vertex. -/
def tIdx (C : Circuit n) (b : Fin C.N) (hb : ¬ b.1 < n) : Fin (C.N - n) :=
  ⟨b.1 - n, by omega⟩

theorem idx_tIdx (C : Circuit n) {b : Fin C.N} (hb : ¬ b.1 < n) : C.idx (C.tIdx b hb) = b := by
  apply Fin.ext; simp only [idx, tIdx, Fin.val_mk]; omega

/-- The edge relation: `v` is an incoming neighbour of `w`. -/
def Edge (C : Circuit n) (v w : Fin C.N) : Prop :=
  ∃ t : Fin (C.N - n), ∃ i : Fin (C.preds t).length, (C.preds t).get i = v ∧ C.idx t = w

/-- Reachability in the graph of a circuit. -/
def Reach (C : Circuit n) (v w : Fin C.N) : Prop := Relation.ReflTransGen C.Edge v w

theorem reach_refl (C : Circuit n) (v : Fin C.N) : C.Reach v v := Relation.ReflTransGen.refl

theorem reach_step (C : Circuit n) {v w : Fin C.N} (h : C.Edge v w) : C.Reach v w :=
  Relation.ReflTransGen.single h

theorem reach_trans (C : Circuit n) {u v w : Fin C.N} (h₁ : C.Reach u v) (h₂ : C.Reach v w) :
    C.Reach u w := h₁.trans h₂

theorem edge_lt (C : Circuit n) {v w : Fin C.N} (h : C.Edge v w) : v.1 < w.1 := by
  obtain ⟨t, i, rfl, rfl⟩ := h
  have hac := C.acyclic t _ (List.get_mem _ i)
  simpa [Circuit.idx] using hac

theorem reach_lt (C : Circuit n) {v w : Fin C.N} (h : C.Reach v w) : v.1 ≤ w.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (le_of_lt (C.edge_lt hstep))

/-- Decompose a path by its last edge, when the target is a non-input vertex. -/
theorem reach_cases_noninput (C : Circuit n) {a b : Fin C.N} (h : C.Reach a b) (hb : ¬ b.1 < n) :
    a = b ∨ ∃ (t : Fin (C.N - n)) (p : Fin (C.preds t).length),
      C.idx t = b ∧ C.Reach a ((C.preds t).get p) := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨c, hc, hstep⟩
  · exact Or.inl rfl
  · obtain ⟨t, p, hp, hidx⟩ := hstep
    exact Or.inr ⟨t, p, hidx, hp ▸ hc⟩

/-- Decompose a path by its first edge. -/
theorem reach_cases_head (C : Circuit n) {a b : Fin C.N} (h : C.Reach a b) :
    a = b ∨ ∃ c, C.Edge a c ∧ C.Reach c b := Relation.ReflTransGen.cases_head h

/-! ### Represented vectors -/

/-- The input vertex corresponding to the `j`-th variable. -/
def inputVertex (C : Circuit n) (j : Fin n) : Fin C.N := ⟨j.1, lt_of_lt_of_le j.2 C.hN⟩

theorem inputVertex_val (C : Circuit n) (j : Fin n) : (C.inputVertex j).1 = j.1 := rfl

/-- The vector represented by a vertex: coordinate `j` is `true` iff input `j` reaches it. -/
noncomputable def repr (C : Circuit n) (v : Fin C.N) : Fin n → Bool := by
  classical
  exact fun j => if C.Reach (C.inputVertex j) v then true else false

/-- No edge enters an input vertex. -/
theorem no_edge_into_input (C : Circuit n) {v : Fin C.N} {j : Fin n}
    (h : C.Edge v (C.inputVertex j)) : False := by
  obtain ⟨t, p, _, hidx⟩ := h
  have : (C.inputVertex j).1 = n + t.1 := by rw [← hidx]; rfl
  simp only [inputVertex, Fin.val_mk] at this
  have := j.2
  omega

/-- No edge enters a vertex whose index is below `n` (an input). -/
theorem no_edge_into_small (C : Circuit n) {v w : Fin C.N} (hw : w.1 < n)
    (h : C.Edge v w) : False := by
  obtain ⟨t, p, _, hidx⟩ := h
  have : w.1 = n + t.1 := by rw [← hidx]; rfl
  omega

/-- The only way to reach an input vertex is to start there. -/
theorem reach_eq_of_input (C : Circuit n) {a : Fin C.N} {j : Fin n}
    (h : C.Reach a (C.inputVertex j)) : a = C.inputVertex j := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨c, _, hstep⟩
  · rfl
  · exact absurd hstep (C.no_edge_into_input)

/-- Every input represents itself and nothing else. -/
theorem reach_inputVertex (C : Circuit n) (i j : Fin n) :
    C.Reach (C.inputVertex i) (C.inputVertex j) ↔ i = j := by
  constructor
  · intro h
    have h' := C.reach_eq_of_input h
    have h2 : (C.inputVertex i).1 = (C.inputVertex j).1 := congrArg Fin.val h'
    exact Fin.ext (by simpa [inputVertex] using h2)
  · intro h; subst h; exact C.reach_refl _

/-- The cone of a family of target vertices `ρ`: all vertices that can reach some `ρ i`. -/
noncomputable def cone (C : Circuit n) {m : ℕ} (ρ : Fin m → Fin C.N) : Finset (Fin C.N) := by
  classical
  exact Finset.univ.filter (fun v => ∃ i, C.Reach v (ρ i))

theorem mem_cone {C : Circuit n} {m : ℕ} {ρ : Fin m → Fin C.N} {v : Fin C.N} :
    v ∈ C.cone ρ ↔ ∃ i, C.Reach v (ρ i) := by
  classical
  simp [cone]

theorem cone_rho (C : Circuit n) {m : ℕ} (ρ : Fin m → Fin C.N) (i : Fin m) :
    ρ i ∈ C.cone ρ := by
  rw [mem_cone]; exact ⟨i, C.reach_refl _⟩

theorem edge_tail_mem_cone {C : Circuit n} {m : ℕ} {ρ : Fin m → Fin C.N} {v w : Fin C.N}
    (he : C.Edge v w) (hw : w ∈ C.cone ρ) : v ∈ C.cone ρ := by
  rw [mem_cone] at hw ⊢
  obtain ⟨i, hi⟩ := hw
  exact ⟨i, (C.reach_step he).trans hi⟩

theorem cone_pred {C : Circuit n} {m : ℕ} {ρ : Fin m → Fin C.N} {t : Fin (C.N - n)}
    {u : Fin C.N} (hu : u ∈ C.preds t) (ht : C.idx t ∈ C.cone ρ) : u ∈ C.cone ρ := by
  obtain ⟨i, hi⟩ := List.get_of_mem hu
  exact C.edge_tail_mem_cone ⟨t, i, hi, rfl⟩ ht

/-- From a cone vertex that is not a row witness, one can step forward inside the cone. -/
theorem exists_succ_of_cone {C : Circuit n} {m : ℕ} {ρ : Fin m → Fin C.N} {v : Fin C.N}
    (hv : v ∈ C.cone ρ) (hrow : ∀ i, ρ i ≠ v) :
    ∃ w, C.Edge v w ∧ w ∈ C.cone ρ := by
  rw [mem_cone] at hv
  obtain ⟨i, hi⟩ := hv
  rcases Relation.ReflTransGen.cases_head hi with heq | ⟨w, hstep, hrest⟩
  · exact absurd heq.symm (hrow i)
  · exact ⟨w, hstep, by rw [mem_cone]; exact ⟨i, hrest⟩⟩

/-- Number of non-input vertices of a circuit: its complexity `C⁺`. -/
def complexity (C : Circuit n) : ℕ := C.N - n

/-- Total number of edges (parallel edges counted with multiplicity). -/
def edgeCount (C : Circuit n) : ℕ := ∑ t : Fin (C.N - n), (C.preds t).length

theorem complexity_le_edgeCount (C : Circuit n) : C.complexity ≤ C.edgeCount := by
  have hcard : C.complexity = ∑ _t : Fin (C.N - n), (1 : ℕ) := by
    unfold Circuit.complexity; simp
  rw [hcard, Circuit.edgeCount]
  exact Finset.sum_le_sum (fun t _ => C.reduced t)

/-- Equivalent complexity: `#edges − #non-input vertices`. -/
def equivComplexity (C : Circuit n) : ℕ := C.edgeCount - C.complexity

/-- The equivalent complexity is the sum of `fan-in − 1` over the non-input vertices. -/
theorem equivComplexity_eq_sum (C : Circuit n) :
    C.equivComplexity = ∑ t : Fin (C.N - n), ((C.preds t).length - 1) := by
  have hne : ∀ t : Fin (C.N - n), ((C.preds t).length - 1) + 1 = (C.preds t).length :=
    fun t => Nat.sub_add_cancel (C.reduced t)
  have h : C.edgeCount
      = (∑ t : Fin (C.N - n), ((C.preds t).length - 1)) + C.complexity := by
    unfold Circuit.edgeCount Circuit.complexity
    rw [show (∑ t : Fin (C.N - n), (C.preds t).length)
          = ∑ t : Fin (C.N - n), (((C.preds t).length - 1) + 1) from
        Finset.sum_congr rfl (fun t _ => (hne t).symm),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
  unfold Circuit.equivComplexity
  rw [h, Nat.add_sub_cancel]

end Circuit

/-! ### The computed matrix and the linear complexity -/

/-- The OR-circuit `C` computes `A` if every row of `A` is represented by some vertex. -/
def Computes {n : ℕ} (C : Circuit n) {m : ℕ} (A : BMat m n) : Prop :=
  ∀ i : Fin m, A i ∈ Set.range C.repr

/-- The complexity `C⁺(A)` of a linear `{∨}`-operator: the least *equivalent complexity*
`#edges − #non-input vertices` of a linear circuit computing `A`.  A gate computing the OR of a
`k`-element set costs `k − 1` binary `∨`-gates, so this is the number of binary OR operations,
which is the complexity used for `C⁺` in Section 3 of the paper. -/
noncomputable def linComplexity {m n : ℕ} (A : BMat m n) : ℕ :=
  sInf { k | ∃ C : Circuit n, C.equivComplexity = k ∧ Computes C A }

/-! ### The reversal construction -/

namespace Circuit

variable {n : ℕ} {C : Circuit n} {m : ℕ} {ρ : Fin m → Fin C.N}

/-- Increasing enumeration of the cone. -/
noncomputable def Kiso (C : Circuit n) (ρ : Fin m → Fin C.N) :
    Fin (C.cone ρ).card ≃o ↥(C.cone ρ) := (C.cone ρ).orderIsoOfFin rfl

/-- The cone vertex at increasing position `i`. -/
noncomputable def Kinc (C : Circuit n) (ρ : Fin m → Fin C.N) (i : Fin (C.cone ρ).card) :
    Fin C.N := (Kiso C ρ i).1

theorem Kinc_mem (C : Circuit n) (ρ : Fin m → Fin C.N) (i : Fin (C.cone ρ).card) :
    Kinc C ρ i ∈ C.cone ρ := (Kiso C ρ i).2

/-- The increasing position of a cone vertex. -/
noncomputable def KposInc (C : Circuit n) (ρ : Fin m → Fin C.N) (v : ↥(C.cone ρ)) :
    Fin (C.cone ρ).card := (Kiso C ρ).symm v

theorem Kinc_KposInc (C : Circuit n) (ρ : Fin m → Fin C.N) (v : ↥(C.cone ρ)) :
    Kinc C ρ (KposInc C ρ v) = v.1 := by simp [Kinc, KposInc]

theorem KposInc_Kinc (C : Circuit n) (ρ : Fin m → Fin C.N) (i : Fin (C.cone ρ).card)
    (h : Kinc C ρ i ∈ C.cone ρ) : KposInc C ρ ⟨Kinc C ρ i, h⟩ = i := by
  simp [Kinc, KposInc]

/-- The cone vertex sitting at decreasing position `i`; this numbers the transposed circuit. -/
noncomputable def Kdec (C : Circuit n) (ρ : Fin m → Fin C.N) (i : Fin (C.cone ρ).card) :
    Fin C.N := Kinc C ρ (Fin.rev i)

theorem Kdec_mem (C : Circuit n) (ρ : Fin m → Fin C.N) (i : Fin (C.cone ρ).card) :
    Kdec C ρ i ∈ C.cone ρ := Kinc_mem C ρ (Fin.rev i)

/-- The decreasing position of a cone vertex. -/
noncomputable def Kpos (C : Circuit n) (ρ : Fin m → Fin C.N) (v : ↥(C.cone ρ)) :
    Fin (C.cone ρ).card := Fin.rev (KposInc C ρ v)

theorem Kdec_Kpos (C : Circuit n) (ρ : Fin m → Fin C.N) (v : ↥(C.cone ρ)) :
    Kdec C ρ (Kpos C ρ v) = v.1 := by
  simp [Kdec, Kpos, Kinc, KposInc, Fin.rev_rev]

theorem Kpos_Kdec (C : Circuit n) (ρ : Fin m → Fin C.N) (t : Fin (C.cone ρ).card)
    (h : Kdec C ρ t ∈ C.cone ρ) : Kpos C ρ ⟨Kdec C ρ t, h⟩ = t := by
  simp [Kdec, Kpos, Kinc, KposInc, Fin.rev_rev]

/-- Edges point forward in the decreasing enumeration. -/
theorem Kpos_lt_of_edge (C : Circuit n) (ρ : Fin m → Fin C.N) {v w : Fin C.N}
    (hv : v ∈ C.cone ρ) (hw : w ∈ C.cone ρ) (he : C.Edge v w) :
    (Kpos C ρ ⟨w, hw⟩).1 < (Kpos C ρ ⟨v, hv⟩).1 := by
  have hlt : (⟨v, hv⟩ : ↥(C.cone ρ)) < ⟨w, hw⟩ := C.edge_lt he
  have h2 := (Kiso C ρ).symm.lt_iff_lt.mpr hlt
  have h2' : ((Kiso C ρ).symm ⟨v, hv⟩).1 < ((Kiso C ρ).symm ⟨w, hw⟩).1 := h2
  simp only [Kpos, KposInc, Fin.val_rev]
  have hb : ((Kiso C ρ).symm ⟨w, hw⟩).1 < (C.cone ρ).card := ((Kiso C ρ).symm ⟨w, hw⟩).2
  have hb2 : ((Kiso C ρ).symm ⟨v, hv⟩).1 < (C.cone ρ).card := ((Kiso C ρ).symm ⟨v, hv⟩).2
  omega

/-- The non-input vertices of `C` lying in the cone, with membership proof attached. -/
noncomputable def KN (C : Circuit n) (ρ : Fin m → Fin C.N) :
    List { t' : Fin (C.N - n) // C.idx t' ∈ C.cone ρ } :=
  (List.finRange (C.N - n)).filterMap (fun t' =>
    if h : C.idx t' ∈ C.cone ρ then some ⟨t', h⟩ else none)

/-- The `i`-th input vertex of the transposed circuit (one per row). -/
def z (C : Circuit n) (ρ : Fin m → Fin C.N) (i : Fin m) : Fin (m + (C.cone ρ).card) :=
  ⟨i.1, by have := i.2; omega⟩

/-- The non-input vertex of the transposed circuit corresponding to a cone vertex. -/
noncomputable def Dv (C : Circuit n) (ρ : Fin m → Fin C.N) (v : ↥(C.cone ρ)) :
    Fin (m + (C.cone ρ).card) :=
  ⟨m + (Kpos C ρ v).1, by have := (Kpos C ρ v).2; omega⟩

/-- A non-input index of the transposed circuit, as a position in the decreasing cone. -/
def Dpos (C : Circuit n) (ρ : Fin m → Fin C.N) (t : Fin (m + (C.cone ρ).card - m)) :
    Fin (C.cone ρ).card := ⟨t.1, by have := t.2; omega⟩

@[simp] theorem z_val (C : Circuit n) (ρ : Fin m → Fin C.N) (i : Fin m) : (z C ρ i).1 = i.1 := rfl
@[simp] theorem Dv_val (C : Circuit n) (ρ : Fin m → Fin C.N) (v : ↥(C.cone ρ)) :
    (Dv C ρ v).1 = m + (Kpos C ρ v).1 := rfl
@[simp] theorem Dpos_val (C : Circuit n) (ρ : Fin m → Fin C.N)
    (t : Fin (m + (C.cone ρ).card - m)) : (Dpos C ρ t).1 = t.1 := rfl

theorem z_inj (C : Circuit n) (ρ : Fin m → Fin C.N) : Function.Injective (z C ρ) := by
  intro i i' h; have h' := congrArg Fin.val h; exact Fin.ext h'

theorem Dv_inj (C : Circuit n) (ρ : Fin m → Fin C.N) : Function.Injective (Dv C ρ) := by
  intro v w h
  have hv : m + (Kpos C ρ v).1 = m + (Kpos C ρ w).1 := congrArg Fin.val h
  have h2 : (Kpos C ρ v).1 = (Kpos C ρ w).1 := by omega
  have h3 : Kpos C ρ v = Kpos C ρ w := Fin.ext h2
  apply Subtype.ext
  rw [← Kdec_Kpos C ρ v, ← Kdec_Kpos C ρ w, h3]

theorem z_ne_Dv (C : Circuit n) (ρ : Fin m → Fin C.N) (i : Fin m) (v : ↥(C.cone ρ)) :
    z C ρ i ≠ Dv C ρ v := by
  intro h; have h1 : i.1 = m + (Kpos C ρ v).1 := congrArg Fin.val h; have := i.2; omega

theorem Dv_proof_irrel (C : Circuit n) (ρ : Fin m → Fin C.N) (v : Fin C.N)
    (h₁ h₂ : v ∈ C.cone ρ) : Dv C ρ ⟨v, h₁⟩ = Dv C ρ ⟨v, h₂⟩ := by
  have hs : (⟨v, h₁⟩ : ↥(C.cone ρ)) = ⟨v, h₂⟩ := Subtype.ext rfl
  simp only [Dv, hs]

/-- Reversed edges entering a vertex of the transposed circuit. -/
noncomputable def DrevPreds (C : Circuit n) (ρ : Fin m → Fin C.N)
    (t : Fin (C.cone ρ).card) : List (Fin (m + (C.cone ρ).card)) :=
  (KN C ρ).flatMap (fun t' =>
    (C.preds t'.1).filterMap (fun x =>
      if x = Kdec C ρ t then some (Dv C ρ ⟨C.idx t'.1, t'.2⟩) else none))

/-- The fresh input edges of the transposed circuit (one per row). -/
noncomputable def DfreshPreds (C : Circuit n) (ρ : Fin m → Fin C.N)
    (t : Fin (C.cone ρ).card) : List (Fin (m + (C.cone ρ).card)) :=
  (List.finRange m).filterMap (fun i => if ρ i = Kdec C ρ t then some (z C ρ i) else none)

/-- Incoming edges of the `t`-th non-input vertex of the transposed circuit. -/
noncomputable def Dpreds (C : Circuit n) (ρ : Fin m → Fin C.N)
    (t : Fin (C.cone ρ).card) : List (Fin (m + (C.cone ρ).card)) :=
  DrevPreds C ρ t ++ DfreshPreds C ρ t

theorem mem_DrevPreds {t : Fin (C.cone ρ).card} {y : Fin (m + (C.cone ρ).card)} :
    y ∈ DrevPreds C ρ t ↔
      ∃ (t' : Fin (C.N - n)) (h : C.idx t' ∈ C.cone ρ) (p : Fin (C.preds t').length),
        (C.preds t').get p = Kdec C ρ t ∧ y = Dv C ρ ⟨C.idx t', h⟩ := by
  constructor
  · intro hy
    simp only [DrevPreds, List.mem_flatMap, List.mem_filterMap] at hy
    obtain ⟨t', _, x, hx, hfx⟩ := hy
    by_cases hx' : x = Kdec C ρ t
    · rw [if_pos hx'] at hfx
      obtain rfl := Option.some.inj hfx
      obtain ⟨p, hp⟩ := List.get_of_mem (l := C.preds t'.1) hx
      exact ⟨t'.1, t'.2, p, hp.trans hx', rfl⟩
    · rw [if_neg hx'] at hfx; exact absurd hfx (by simp)
  · rintro ⟨t', h, p, hp, rfl⟩
    simp only [DrevPreds, List.mem_flatMap, List.mem_filterMap]
    refine ⟨⟨t', h⟩, ?_, (C.preds t').get p, List.get_mem _ p, ?_⟩
    · simp only [KN, List.mem_filterMap]
      exact ⟨t', by simp, by rw [dif_pos h]⟩
    · rw [if_pos hp]

theorem mem_DfreshPreds {t : Fin (C.cone ρ).card} {y : Fin (m + (C.cone ρ).card)} :
    y ∈ DfreshPreds C ρ t ↔ ∃ i : Fin m, ρ i = Kdec C ρ t ∧ y = z C ρ i := by
  simp only [DfreshPreds, List.mem_filterMap]
  constructor
  · rintro ⟨i, _, hi⟩
    by_cases hρ : ρ i = Kdec C ρ t
    · rw [if_pos hρ] at hi; exact ⟨i, hρ, (Option.some.inj hi).symm⟩
    · rw [if_neg hρ] at hi; exact absurd hi (by simp)
  · rintro ⟨i, hρ, rfl⟩
    exact ⟨i, by simp, by rw [if_pos hρ]⟩

/-- The transposed circuit: `m` fresh inputs together with the cone of the row witnesses, all
edges reversed. -/
@[reducible] noncomputable def D (C : Circuit n) (ρ : Fin m → Fin C.N) : Circuit m where
  N := m + (C.cone ρ).card
  hN := Nat.le_add_right _ _
  preds := fun t => Dpreds C ρ (Dpos C ρ t)
  acyclic := by
    intro t u hu
    simp only [Dpreds, List.mem_append] at hu
    rcases hu with hu | hu
    · rw [mem_DrevPreds] at hu
      obtain ⟨t', h, p, hp, rfl⟩ := hu
      have he : C.Edge (Kdec C ρ (Dpos C ρ t)) (C.idx t') := ⟨t', p, hp, rfl⟩
      have hlt := Kpos_lt_of_edge C ρ (Kdec_mem C ρ (Dpos C ρ t)) h he
      have h2 : (Kpos C ρ ⟨Kdec C ρ (Dpos C ρ t),
          Kdec_mem C ρ (Dpos C ρ t)⟩).1 = t.1 := by
        rw [Kpos_Kdec C ρ (Dpos C ρ t) (Kdec_mem C ρ (Dpos C ρ t)), Dpos_val]
      simp only [Dv_val]; omega
    · rw [mem_DfreshPreds] at hu
      obtain ⟨i, _, rfl⟩ := hu
      simp only [z_val]; have := i.2; omega
  reduced := by
    intro t
    have hu : Kdec C ρ (Dpos C ρ t) ∈ C.cone ρ := Kdec_mem C ρ (Dpos C ρ t)
    by_cases hwit : ∃ i : Fin m, ρ i = Kdec C ρ (Dpos C ρ t)
    · obtain ⟨i, hi⟩ := hwit
      have hmem : z C ρ i ∈ DfreshPreds C ρ (Dpos C ρ t) := mem_DfreshPreds.mpr ⟨i, hi, rfl⟩
      have hpos : 0 < (DfreshPreds C ρ (Dpos C ρ t)).length :=
        List.length_pos_iff.mpr (by intro h; rw [h] at hmem; simp at hmem)
      simp only [Dpreds, List.length_append]; omega
    · push Not at hwit
      obtain ⟨w, he, hw⟩ := exists_succ_of_cone hu hwit
      obtain ⟨t', p, hp1, hp2⟩ := he
      have hidx : C.idx t' ∈ C.cone ρ := hp2 ▸ hw
      have hmem : Dv C ρ ⟨C.idx t', hidx⟩ ∈ DrevPreds C ρ (Dpos C ρ t) :=
        mem_DrevPreds.mpr ⟨t', hidx, p, hp1, rfl⟩
      have hpos : 0 < (DrevPreds C ρ (Dpos C ρ t)).length :=
        List.length_pos_iff.mpr (by intro h; rw [h] at hmem; simp at hmem)
      simp only [Dpreds, List.length_append]; omega

end Circuit

/-! ### Reachability in the transposed circuit -/

namespace Circuit

variable {n : ℕ} {C : Circuit n} {m : ℕ} {ρ : Fin m → Fin C.N}

/-- Predecessors of the `t`-th vertex of `D` are `Dpreds` of the matching decreasing-cone
position. -/
theorem D_preds_apply (C : Circuit n) {m : ℕ} (ρ : Fin m → Fin C.N)
    (t : Fin ((D C ρ).N - m)) : (D C ρ).preds t = Dpreds C ρ (Dpos C ρ t) := rfl

/-- The fresh inputs `z i` are exactly the inputs of `D`. -/
theorem z_eq_inputVertex (C : Circuit n) (ρ : Fin m → Fin C.N) (i : Fin m) :
    z C ρ i = (D C ρ).inputVertex i := by
  apply Fin.ext; rfl

/-- The non-input index of `D` corresponding to a cone vertex `v`. -/
noncomputable def Dni (C : Circuit n) (ρ : Fin m → Fin C.N) (v : ↥(C.cone ρ)) :
    Fin ((D C ρ).N - m) :=
  ⟨(Kpos C ρ v).1, by
    rw [show (D C ρ).N - m = (C.cone ρ).card from Nat.add_sub_cancel_left _ _]
    exact (Kpos C ρ v).2⟩

theorem D_idx_Dni (C : Circuit n) (ρ : Fin m → Fin C.N) (v : ↥(C.cone ρ)) :
    (D C ρ).idx (Dni C ρ v) = Dv C ρ v := by
  apply Fin.ext
  simp only [Circuit.idx, Dni, Dv, Fin.val_mk]

theorem D_preds_Dni (C : Circuit n) (ρ : Fin m → Fin C.N) (v : ↥(C.cone ρ)) :
    (D C ρ).preds (Dni C ρ v) = Dpreds C ρ (Kpos C ρ v) := by
  show Dpreds C ρ (Dpos C ρ (Dni C ρ v)) = _
  congr 1

/-- A directed edge of `D` into `Dv v` comes either from `Dv u` where `v → u` is a cone edge of
`C`, or from a fresh input `z i` whose witness is `v`. -/
theorem edge_into_Dv {v : ↥(C.cone ρ)} {y : Fin (m + (C.cone ρ).card)}
    (h : (D C ρ).Edge y (Dv C ρ v)) :
    (∃ u : ↥(C.cone ρ), C.Edge v.1 u.1 ∧ y = Dv C ρ u) ∨
    (∃ i : Fin m, ρ i = v.1 ∧ y = z C ρ i) := by
  obtain ⟨t, p, hp, hidx⟩ := h
  have hidxv : (D C ρ).idx t = Dv C ρ v := hidx
  have ht : t = Dni C ρ v := by
    have h1 : (D C ρ).idx (Dni C ρ v) = Dv C ρ v := D_idx_Dni C ρ v
    exact (D C ρ).idx_inj (hidxv.trans h1.symm)
  have hmem0 : y ∈ (D C ρ).preds t := hp ▸ List.get_mem _ p
  rw [ht, D_preds_Dni] at hmem0
  have hmem : y ∈ Dpreds C ρ (Kpos C ρ v) := hmem0
  rw [Dpreds, List.mem_append] at hmem
  rcases hmem with hrev | hfresh
  · rw [mem_DrevPreds] at hrev
    obtain ⟨t', hcone, q, hq, rfl⟩ := hrev
    rw [Kdec_Kpos] at hq
    left
    exact ⟨⟨C.idx t', hcone⟩, ⟨t', q, hq, rfl⟩, rfl⟩
  · rw [mem_DfreshPreds] at hfresh
    obtain ⟨i, hρ, rfl⟩ := hfresh
    right
    refine ⟨i, ?_, rfl⟩
    rw [hρ, Kdec_Kpos]

/-- Cone membership transports along `C.idx t = w`. -/
theorem tIdx_cone (C : Circuit n) (ρ : Fin m → Fin C.N) {t : Fin (C.N - n)} {w : Fin C.N}
    (hidx : C.idx t = w) (hw : w ∈ C.cone ρ) : C.idx t ∈ C.cone ρ := hidx ▸ hw

/-- Reachability correspondence (forward): if `v` reaches the witness `ρ i` in `C`, then the
fresh input `z i` reaches `Dv v` in `D`. -/
theorem D_reach_of_reach (C : Circuit n) (ρ : Fin m → Fin C.N) (i : Fin m) :
    ∀ v : ↥(C.cone ρ), C.Reach v.1 (ρ i) → (D C ρ).Reach (z C ρ i) (Dv C ρ v) := by
  intro v
  refine WellFounded.induction (measure (fun v : ↥(C.cone ρ) => (Kpos C ρ v).1)).wf
    (C := fun v => C.Reach v.1 (ρ i) → (D C ρ).Reach (z C ρ i) (Dv C ρ v)) v ?_
  intro v ih hreach
  rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨w, hstep, hrest⟩
  · have hveq : v.1 = ρ i := heq
    have hmem : z C ρ i ∈ (D C ρ).preds (Dni C ρ v) := by
      rw [D_preds_Dni, Dpreds, List.mem_append]
      right; rw [mem_DfreshPreds]
      exact ⟨i, by rw [Kdec_Kpos]; exact hveq.symm, rfl⟩
    obtain ⟨q, hq⟩ := List.get_of_mem hmem
    exact (D C ρ).reach_step ⟨Dni C ρ v, q, hq, (D_idx_Dni C ρ v).symm⟩
  · have hwcone : w ∈ C.cone ρ := by rw [mem_cone]; exact ⟨i, hrest⟩
    have hlth := Kpos_lt_of_edge C ρ v.2 hwcone hstep
    have hih := ih ⟨w, hwcone⟩ hlth hrest
    obtain ⟨t, q, hq, hidx⟩ := hstep
    cases hidx
    have hmem : Dv C ρ ⟨C.idx t, hwcone⟩ ∈ (D C ρ).preds (Dni C ρ v) := by
      rw [D_preds_Dni, Dpreds, List.mem_append]
      left; rw [mem_DrevPreds]
      exact ⟨t, hwcone, q, by rw [Kdec_Kpos]; exact hq, rfl⟩
    obtain ⟨q2, hq2⟩ := List.get_of_mem hmem
    have step : (D C ρ).Edge (Dv C ρ ⟨C.idx t, hwcone⟩) (Dv C ρ v) :=
      ⟨Dni C ρ v, q2, hq2, (D_idx_Dni C ρ v).symm⟩
    exact hih.trans ((D C ρ).reach_step step)

/-- The vertex at index `u` of `D`, when `u` is non-input, equals `Dv` of a cone vertex. -/
theorem Dv_of_noninput (C : Circuit n) (ρ : Fin m → Fin C.N) (u : Fin (m + (C.cone ρ).card))
    (hu : ¬ u.1 < m) :
    ∃ v : ↥(C.cone ρ), u = Dv C ρ v := by
  have hge : m ≤ u.1 := by omega
  have hcard : (D C ρ).N - m = (C.cone ρ).card := Nat.add_sub_cancel_left _ _
  set t : Fin (C.cone ρ).card := ⟨u.1 - m, by omega⟩ with htdef
  refine ⟨⟨Kdec C ρ t, Kdec_mem C ρ t⟩, ?_⟩
  have hk : (Kpos C ρ ⟨Kdec C ρ t, Kdec_mem C ρ t⟩).1 = t.1 := by
    rw [Kpos_Kdec C ρ t (Kdec_mem C ρ t)]
  have ht : t.1 = u.1 - m := rfl
  apply Fin.ext
  simp only [Dv, Fin.val_mk, hk, ht]
  omega

/-- For a non-input target `u`, an incoming edge of `D` either comes from `Dv u0` with a cone
edge `v0 → u0` where `u = Dv v0`, or from a fresh input `z k`. -/
theorem edge_into_noninput (C : Circuit n) (ρ : Fin m → Fin C.N)
    {u : Fin (m + (C.cone ρ).card)} (hu : ¬ u.1 < m) {y : Fin (m + (C.cone ρ).card)}
    (h : (D C ρ).Edge y u) :
    (∃ (v0 : ↥(C.cone ρ)) (u0 : ↥(C.cone ρ)), u = Dv C ρ v0 ∧ C.Edge v0.1 u0.1 ∧
        y = Dv C ρ u0) ∨
    (∃ k : Fin m, y = z C ρ k) := by
  have hge : m ≤ u.1 := by omega
  have hcard : (D C ρ).N - m = (C.cone ρ).card := Nat.add_sub_cancel_left _ _
  set t : Fin (C.cone ρ).card := ⟨u.1 - m, by omega⟩ with htdef
  have ht : t.1 = u.1 - m := rfl
  let v0 : ↥(C.cone ρ) := ⟨Kdec C ρ t, Kdec_mem C ρ t⟩
  have huv : u = Dv C ρ v0 := by
    apply Fin.ext
    simp only [Dv, Fin.val_mk, v0]
    have hk : (Kpos C ρ ⟨Kdec C ρ t, Kdec_mem C ρ t⟩).1 = t.1 := by
      rw [Kpos_Kdec C ρ t (Kdec_mem C ρ t)]
    rw [hk, ht]; omega
  have h' : (D C ρ).Edge y (Dv C ρ v0) := huv ▸ h
  rcases edge_into_Dv (C := C) (ρ := ρ) (v := v0) h' with ⟨u0, hedge, hy⟩ | ⟨k, _, hzk⟩
  · exact Or.inl ⟨v0, u0, huv, hedge, hy⟩
  · exact Or.inr ⟨k, hzk⟩

/-- An edge of `D` from the fresh input `z i` to `Dv v` forces `v = ρ i`. -/
theorem edge_from_z_witness (C : Circuit n) (ρ : Fin m → Fin C.N) (i : Fin m)
    (v : ↥(C.cone ρ)) (h : (D C ρ).Edge (z C ρ i) (Dv C ρ v)) : ρ i = v.1 := by
  rcases edge_into_Dv (C := C) (ρ := ρ) (v := v) h with ⟨u0, _, hy⟩ | ⟨k, hρk, hzk⟩
  · exact absurd hy (z_ne_Dv C ρ i u0)
  · have hki : k = i := z_inj C ρ hzk.symm
    rw [hki] at hρk; exact hρk

/-- Reachability correspondence (backward): if `u` is reachable in `D` from the fresh input
`z i`, then either `u` is that input or `u = Dv w` with `w` reaching `ρ i` in `C`. -/
theorem reach_of_D_reach (C : Circuit n) (ρ : Fin m → Fin C.N) (i : Fin m) :
    ∀ u : Fin (m + (C.cone ρ).card), (D C ρ).Reach (z C ρ i) u →
      u = z C ρ i ∨ ∃ w : ↥(C.cone ρ), u = Dv C ρ w ∧ C.Reach w.1 (ρ i) := by
  intro u
  refine WellFounded.induction (measure (fun u : Fin (m + (C.cone ρ).card) => u.1)).wf
    (C := fun u => (D C ρ).Reach (z C ρ i) u →
      u = z C ρ i ∨ ∃ w : ↥(C.cone ρ), u = Dv C ρ w ∧ C.Reach w.1 (ρ i)) u ?_
  intro u ih hreach
  rcases Relation.ReflTransGen.cases_tail hreach with heq | ⟨c, hc, hstep⟩
  · exact Or.inl heq
  · have hc_lt : c.1 < u.1 := (D C ρ).edge_lt hstep
    rcases ih c hc_lt hc with hstart | ⟨w, hcw, hreachw⟩
    · subst hstart
      by_cases hu : u.1 < m
      · exact absurd hstep ((D C ρ).no_edge_into_small hu)
      · obtain ⟨v, huv⟩ := Dv_of_noninput C ρ u hu
        have hzv : (D C ρ).Edge (z C ρ i) (Dv C ρ v) := huv ▸ hstep
        have hρ : ρ i = v.1 := edge_from_z_witness C ρ i v hzv
        refine Or.inr ⟨v, huv, ?_⟩
        rw [← hρ]; exact C.reach_refl _
    · subst hcw
      by_cases hu : u.1 < m
      · exact absurd hstep ((D C ρ).no_edge_into_small hu)
      · obtain ⟨v, huv⟩ := Dv_of_noninput C ρ u hu
        have hzv : (D C ρ).Edge (Dv C ρ w) (Dv C ρ v) := huv ▸ hstep
        rcases edge_into_Dv (C := C) (ρ := ρ) (v := v) hzv with ⟨u0, hedge, hy⟩ | ⟨k, hρk, hzk⟩
        · have hu0w : u0 = w := Dv_inj (C := C) (ρ := ρ) hy.symm
          refine Or.inr ⟨v, huv, ?_⟩
          rw [hu0w] at hedge
          exact C.reach_step hedge |>.trans hreachw
        · exact absurd hzk.symm (z_ne_Dv C ρ k w)

/-- The transposed circuit has `m` fresh inputs and `|cone|` non-input vertices. -/
theorem D_complexity (C : Circuit n) (ρ : Fin m → Fin C.N) :
    (D C ρ).complexity = (C.cone ρ).card := by
  show m + (C.cone ρ).card - m = (C.cone ρ).card
  exact Nat.add_sub_cancel_left m _

/-- Edges of `C` whose head lies in the cone. -/
noncomputable def Ed (C : Circuit n) (ρ : Fin m → Fin C.N) : ℕ :=
  ∑ t : Fin (C.N - n), if C.idx t ∈ C.cone ρ then (C.preds t).length else 0

/-- Edges of `C` whose head lies outside the cone. -/
noncomputable def Eout (C : Circuit n) (ρ : Fin m → Fin C.N) : ℕ :=
  ∑ t : Fin (C.N - n), if C.idx t ∈ C.cone ρ then 0 else (C.preds t).length

theorem edgeCount_eq (C : Circuit n) (ρ : Fin m → Fin C.N) :
    C.edgeCount = C.Ed ρ + C.Eout ρ := by
  unfold Circuit.edgeCount Ed Eout
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : C.idx t ∈ C.cone ρ <;> simp [h]

section Count

variable {M : Type*} [AddCommMonoid M]

theorem sum_get_map {α : Type*} (l : List α) (f : α → M) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  have h : (List.ofFn (fun i : Fin l.length => f (l.get i))) = List.map f (List.ofFn l.get) :=
    (List.map_ofFn).symm
  rw [h, List.ofFn_get]

theorem sum_flatMap {α β : Type*} (l : List α) (g : α → List β) (F : β → M) :
    ((l.flatMap g).map F).sum = (l.map (fun a => ((g a).map F).sum)).sum := by
  rw [List.map_flatMap]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem sum_filterMap {α β : Type*} (l : List α) (g : α → Option β) (F : β → M) :
    ((l.filterMap g).map F).sum
      = (l.map (fun x => match g x with | some b => F b | none => 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : g a with
    | none => simp only [List.filterMap_cons, h, List.map_cons, List.sum_cons, zero_add]; exact ih
    | some b => simp only [List.filterMap_cons, h, List.map_cons, List.sum_cons]; rw [ih]

theorem sum_finRange_map {k : ℕ} (G : Fin k → M) :
    ((List.finRange k).map G).sum = ∑ i : Fin k, G i := by
  rw [show List.finRange k = List.ofFn (fun i : Fin k => i) from rfl, List.map_ofFn]
  simp [List.sum_ofFn]

theorem sum_map_filterMap_single {α β : Type*} [DecidableEq α] (l : List α) (v : α) (c : β)
    (F : β → M) :
    ((l.filterMap (fun x => if x = v then some c else none)).map F).sum
      = (∑ p : Fin l.length, if l.get p = v then F c else 0) := by
  rw [sum_filterMap]
  rw [← sum_get_map]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split <;> simp_all

end Count

theorem sum_KN_map {M : Type*} [AddCommMonoid M]
    (H : { t' : Fin (C.N - n) // C.idx t' ∈ C.cone ρ } → M) :
    ((KN C ρ).map H).sum
      = ∑ t' : Fin (C.N - n), if h : C.idx t' ∈ C.cone ρ then H ⟨t', h⟩ else 0 := by
  rw [KN, sum_filterMap, sum_finRange_map]
  refine Finset.sum_congr rfl (fun t' _ => ?_)
  by_cases h : C.idx t' ∈ C.cone ρ <;> simp [h]

section Count2

variable {M : Type*} [AddCommMonoid M]

theorem sum_DrevPreds (t : Fin (C.cone ρ).card) (F : Fin (m + (C.cone ρ).card) → M) :
    ((DrevPreds C ρ t).map F).sum
      = ∑ t' : Fin (C.N - n),
          if h : C.idx t' ∈ C.cone ρ then
            ∑ p : Fin (C.preds t').length,
              (if (C.preds t').get p = Kdec C ρ t then F (Dv C ρ ⟨C.idx t', h⟩) else 0)
          else 0 := by
  rw [DrevPreds, sum_flatMap]
  rw [sum_KN_map]
  apply Finset.sum_congr rfl
  intro t' _
  by_cases h : C.idx t' ∈ C.cone ρ
  · rw [dif_pos h, dif_pos h]
    exact sum_map_filterMap_single (C.preds t') (Kdec C ρ t) (Dv C ρ ⟨C.idx t', h⟩) F
  · rw [dif_neg h, dif_neg h]

theorem sum_DfreshPreds (t : Fin (C.cone ρ).card) (F : Fin (m + (C.cone ρ).card) → M) :
    ((DfreshPreds C ρ t).map F).sum
      = ∑ j : Fin m, if ρ j = Kdec C ρ t then F (z C ρ j) else 0 := by
  rw [DfreshPreds, sum_filterMap, sum_finRange_map]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : ρ j = Kdec C ρ t <;> simp [h]

end Count2

theorem sum_fin_ite_one {k : ℕ} (p : Fin k → Prop) [DecidablePred p] :
    (∑ i : Fin k, if p i then (1:ℕ) else 0) = (Finset.univ.filter p).card := by
  rw [Finset.card_filter]

theorem length_eq_sum_map_one (l : List (Fin (m + (C.cone ρ).card))) :
    (l.map (fun _ => (1:ℕ))).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, Nat.add_comm]

theorem length_DfreshPreds (C : Circuit n) (ρ : Fin m → Fin C.N) (t : Fin (C.cone ρ).card) :
    (DfreshPreds C ρ t).length
      = (Finset.univ.filter (fun j : Fin m => ρ j = Kdec C ρ t)).card := by
  rw [← length_eq_sum_map_one (DfreshPreds C ρ t), sum_DfreshPreds, Finset.card_filter]

theorem length_DrevPreds (C : Circuit n) (ρ : Fin m → Fin C.N) (t : Fin (C.cone ρ).card) :
    (DrevPreds C ρ t).length
      = ∑ t' : Fin (C.N - n),
          if h : C.idx t' ∈ C.cone ρ then
            (Finset.univ.filter (fun p : Fin (C.preds t').length =>
              (C.preds t').get p = Kdec C ρ t)).card
          else 0 := by
  rw [← length_eq_sum_map_one (DrevPreds C ρ t), sum_DrevPreds]
  apply Finset.sum_congr rfl
  intro t' _
  by_cases h : C.idx t' ∈ C.cone ρ
  · rw [dif_pos h, dif_pos h, sum_fin_ite_one]
  · rw [dif_neg h, dif_neg h]

theorem Kinc_inj (C : Circuit n) (ρ : Fin m → Fin C.N) : Function.Injective (Kinc C ρ) := by
  intro i j h; exact (Kiso C ρ).injective (Subtype.ext h)

theorem Kdec_inj (C : Circuit n) (ρ : Fin m → Fin C.N) : Function.Injective (Kdec C ρ) := by
  intro i j h; exact Fin.rev_inj.mp (Kinc_inj C ρ h)

theorem card_fiber_Kdec (C : Circuit n) (ρ : Fin m → Fin C.N) {t' : Fin (C.N - n)}
    (h : C.idx t' ∈ C.cone ρ) :
    (∑ t : Fin (C.cone ρ).card,
      (Finset.univ.filter (fun p : Fin (C.preds t').length =>
        (C.preds t').get p = Kdec C ρ t)).card) = (C.preds t').length := by
  have hterm : ∀ t : Fin (C.cone ρ).card,
      (Finset.univ.filter (fun p : Fin (C.preds t').length =>
        (C.preds t').get p = Kdec C ρ t)).card
      = ∑ p : Fin (C.preds t').length,
          (if (C.preds t').get p = Kdec C ρ t then 1 else 0) :=
    fun t => (sum_fin_ite_one
      (fun p : Fin (C.preds t').length => (C.preds t').get p = Kdec C ρ t)).symm
  simp only [hterm]
  rw [Finset.sum_comm (β := ℕ)]
  have hinner : ∀ p : Fin (C.preds t').length,
      (∑ t : Fin (C.cone ρ).card,
        (if (C.preds t').get p = Kdec C ρ t then (1 : ℕ) else 0)) = (1 : ℕ) := by
    intro p
    have hv : (C.preds t').get p ∈ C.cone ρ :=
      C.cone_pred (List.get_mem (C.preds t') p) h
    refine (Finset.sum_eq_single
      (f := fun t : Fin (C.cone ρ).card =>
        (if (C.preds t').get p = Kdec C ρ t then (1 : ℕ) else 0))
      (s := Finset.univ) (Kpos C ρ ⟨(C.preds t').get p, hv⟩) ?_ ?_).trans ?_
    · intro b _ hb
      show (if (C.preds t').get p = Kdec C ρ b then (1 : ℕ) else 0) = 0
      rw [if_neg]
      intro hbv
      exact hb (Kdec_inj C ρ (by rw [hbv.symm, Kdec_Kpos]))
    · intro habs; exact absurd (Finset.mem_univ _) habs
    · show (if (C.preds t').get p = Kdec C ρ
        (Kpos C ρ ⟨(C.preds t').get p, hv⟩) then (1 : ℕ) else 0) = 1
      rw [Kdec_Kpos, if_pos rfl]
  have hsum : (∑ p : Fin (C.preds t').length,
      ∑ t : Fin (C.cone ρ).card,
        (if (C.preds t').get p = Kdec C ρ t then 1 else 0))
      = ∑ p : Fin (C.preds t').length, (1 : ℕ) :=
    Finset.sum_congr rfl (fun p _ => hinner p)
  rw [hsum]; simp

theorem sum_length_DrevPreds (C : Circuit n) (ρ : Fin m → Fin C.N) :
    (∑ t : Fin (C.cone ρ).card, (DrevPreds C ρ t).length) = C.Ed ρ := by
  have hterm : ∀ t : Fin (C.cone ρ).card,
      (DrevPreds C ρ t).length
      = ∑ t' : Fin (C.N - n),
          if h : C.idx t' ∈ C.cone ρ then
            (Finset.univ.filter (fun p : Fin (C.preds t').length =>
              (C.preds t').get p = Kdec C ρ t)).card
          else 0 := fun t => length_DrevPreds C ρ t
  simp only [hterm]
  rw [Finset.sum_comm (β := ℕ)]
  unfold Ed
  apply Finset.sum_congr rfl
  intro t' _
  by_cases h : C.idx t' ∈ C.cone ρ
  · simp only [dif_pos h, if_pos h]; exact card_fiber_Kdec C ρ h
  · simp only [dif_neg h, if_neg h, Finset.sum_const_zero]

theorem sum_length_DfreshPreds (C : Circuit n) (ρ : Fin m → Fin C.N) :
    (∑ t : Fin (C.cone ρ).card, (DfreshPreds C ρ t).length) = m := by
  have hterm : ∀ t : Fin (C.cone ρ).card,
      (DfreshPreds C ρ t).length
      = ∑ i : Fin m, (if ρ i = Kdec C ρ t then 1 else 0) := by
    intro t; rw [length_DfreshPreds]
    exact (sum_fin_ite_one (fun i : Fin m => ρ i = Kdec C ρ t)).symm
  simp only [hterm]
  rw [Finset.sum_comm (β := ℕ)]
  have hinner : ∀ i : Fin m,
      (∑ t : Fin (C.cone ρ).card, (if ρ i = Kdec C ρ t then (1 : ℕ) else 0)) = (1 : ℕ) := by
    intro i
    refine (Finset.sum_eq_single
      (f := fun t : Fin (C.cone ρ).card => (if ρ i = Kdec C ρ t then (1 : ℕ) else 0))
      (s := Finset.univ) (Kpos C ρ ⟨ρ i, cone_rho C ρ i⟩) ?_ ?_).trans ?_
    · intro b _ hb
      show (if ρ i = Kdec C ρ b then (1 : ℕ) else 0) = 0
      rw [if_neg]
      intro hbv; exact hb (Kdec_inj C ρ (by rw [hbv.symm, Kdec_Kpos]))
    · intro habs; exact absurd (Finset.mem_univ _) habs
    · show (if ρ i = Kdec C ρ (Kpos C ρ ⟨ρ i, cone_rho C ρ i⟩) then (1 : ℕ) else 0) = 1
      rw [Kdec_Kpos, if_pos rfl]
  have hsum : (∑ i : Fin m,
      ∑ t : Fin (C.cone ρ).card, (if ρ i = Kdec C ρ t then 1 else 0))
      = ∑ i : Fin m, (1 : ℕ) := Finset.sum_congr rfl (fun i _ => hinner i)
  rw [hsum]; simp

theorem sum_Dpos (C : Circuit n) (ρ : Fin m → Fin C.N) (F : Fin (C.cone ρ).card → ℕ) :
    (∑ t : Fin ((D C ρ).N - m), F (Dpos C ρ t)) = ∑ t : Fin (C.cone ρ).card, F t := by
  have hN : (D C ρ).N - m = (C.cone ρ).card := by
    show m + (C.cone ρ).card - m = _
    exact Nat.add_sub_cancel_left m _
  exact Fintype.sum_equiv (finCongr hN) (fun t => F (Dpos C ρ t)) (fun t => F t)
    (fun t => congrArg F (Fin.ext (by simp [Dpos, finCongr])))

theorem D_edgeCount (C : Circuit n) (ρ : Fin m → Fin C.N) :
    (D C ρ).edgeCount = C.Ed ρ + m := by
  show (∑ t : Fin ((D C ρ).N - m), (Dpreds C ρ (Dpos C ρ t)).length) = C.Ed ρ + m
  have hsplit : ∀ t : Fin ((D C ρ).N - m),
      (Dpreds C ρ (Dpos C ρ t)).length
      = (DrevPreds C ρ (Dpos C ρ t)).length
        + (DfreshPreds C ρ (Dpos C ρ t)).length := by
    intro t; rw [Dpreds, List.length_append]
  simp only [hsplit, Finset.sum_add_distrib]
  rw [sum_Dpos C ρ (fun t => (DrevPreds C ρ t).length),
      sum_Dpos C ρ (fun t => (DfreshPreds C ρ t).length),
      sum_length_DrevPreds, sum_length_DfreshPreds]

theorem inputVertex_mem_cone (C : Circuit n) (ρ : Fin m → Fin C.N) (A : BMat m n)
    (hρ : ∀ i, C.repr (ρ i) = A i) (hcol : ∀ j : Fin n, ∃ i : Fin m, A i j = true)
    (j : Fin n) : C.inputVertex j ∈ C.cone ρ := by
  obtain ⟨i, hi⟩ := hcol j
  rw [mem_cone]
  refine ⟨i, ?_⟩
  -- C.repr (ρ i) j = (if Reach then true else false), equals A i j = true
  have h2 := congrFun (hρ i) j
  have : C.repr (ρ i) j = true := by rw [h2]; exact hi
  simpa [Circuit.repr] using this

theorem n_le_cone_card (C : Circuit n) (ρ : Fin m → Fin C.N)
    (hin : ∀ j : Fin n, C.inputVertex j ∈ C.cone ρ) : n ≤ (C.cone ρ).card := by
  have hinj : Function.Injective
      (fun j : Fin n => (⟨C.inputVertex j, hin j⟩ : ↥(C.cone ρ))) := by
    intro a b hab
    have h2 := congrArg (fun v : ↥(C.cone ρ) => (v.1 : Fin C.N)) hab
    exact Fin.ext (by simpa [inputVertex] using h2)
  have := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_coe] using this

/-- The vertices outside the cone, as non-input indices. -/
noncomputable def S (C : Circuit n) (ρ : Fin m → Fin C.N) : Finset (Fin (C.N - n)) :=
  Finset.univ.filter (fun t => C.idx t ∉ C.cone ρ)

theorem Eout_eq_sum_S (C : Circuit n) (ρ : Fin m → Fin C.N) :
    C.Eout ρ = ∑ t ∈ C.S ρ, (C.preds t).length := by
  unfold Eout S
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : C.idx t ∈ C.cone ρ <;> simp [h]

theorem S_card_le_Eout (C : Circuit n) (ρ : Fin m → Fin C.N) :
    (C.S ρ).card ≤ C.Eout ρ := by
  rw [Eout_eq_sum_S]
  have hcard : (C.S ρ).card = ∑ t ∈ C.S ρ, (1 : ℕ) := by simp
  rw [hcard]
  exact Finset.sum_le_sum (fun t _ => C.reduced t)

theorem N_le_Eout_add_cone (C : Circuit n) (ρ : Fin m → Fin C.N)
    (hin : ∀ j : Fin n, C.inputVertex j ∈ C.cone ρ) :
    C.N ≤ C.Eout ρ + (C.cone ρ).card := by
  classical
  have hsub : (Finset.univ : Finset (Fin C.N)) ⊆ C.cone ρ ∪ (C.S ρ).image C.idx := by
    intro v _
    by_cases hv : v ∈ C.cone ρ
    · exact Finset.mem_union_left _ hv
    · apply Finset.mem_union_right
      have hvn : ¬ v.1 < n := by
        intro hlt
        refine hv ?_
        have hv' : C.inputVertex ⟨v.1, hlt⟩ = v := Fin.ext rfl
        rw [← hv']
        exact hin ⟨v.1, hlt⟩
      refine Finset.mem_image.mpr ⟨C.tIdx v hvn, ?_, C.idx_tIdx hvn⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [C.idx_tIdx hvn]; exact hv
  calc C.N = (Finset.univ : Finset (Fin C.N)).card := by simp
    _ ≤ (C.cone ρ ∪ (C.S ρ).image C.idx).card := Finset.card_le_card hsub
    _ ≤ (C.cone ρ).card + ((C.S ρ).image C.idx).card := Finset.card_union_le _ _
    _ ≤ (C.cone ρ).card + (C.S ρ).card :=
        Nat.add_le_add_left Finset.card_image_le _
    _ ≤ (C.cone ρ).card + C.Eout ρ := Nat.add_le_add_left (S_card_le_Eout C ρ) _
    _ = C.Eout ρ + (C.cone ρ).card := Nat.add_comm _ _

theorem D_equivComplexity (C : Circuit n) (ρ : Fin m → Fin C.N) :
    (D C ρ).equivComplexity = (C.Ed ρ + m) - (C.cone ρ).card := by
  rw [Circuit.equivComplexity, D_edgeCount, D_complexity]

theorem D_equiv_add_le (C : Circuit n) (ρ : Fin m → Fin C.N)
    (hnk : n ≤ (C.cone ρ).card) (hN : C.N ≤ C.Eout ρ + (C.cone ρ).card) :
    (D C ρ).equivComplexity + n ≤ C.equivComplexity + m := by
  have hD : (D C ρ).edgeCount = C.Ed ρ + m := D_edgeCount C ρ
  have hDc : (D C ρ).complexity = (C.cone ρ).card := D_complexity C ρ
  have hE : C.edgeCount = C.Ed ρ + C.Eout ρ := edgeCount_eq C ρ
  have hkE : (C.cone ρ).card ≤ C.Ed ρ + m := by
    have h1 : (D C ρ).complexity ≤ (D C ρ).edgeCount := Circuit.complexity_le_edgeCount (D C ρ)
    rwa [hDc, hD] at h1
  have hEN : C.N - n ≤ C.Ed ρ + C.Eout ρ := by
    have h1 : C.complexity ≤ C.edgeCount := Circuit.complexity_le_edgeCount C
    rw [edgeCount_eq C ρ] at h1
    exact h1
  have hLeq : (D C ρ).equivComplexity + n = (C.Ed ρ + m) - (C.cone ρ).card + n := by
    show (D C ρ).edgeCount - (D C ρ).complexity + n = _
    rw [hD, hDc]
  have hReq : C.equivComplexity + m = (C.Ed ρ + C.Eout ρ) - (C.N - n) + m := by
    show C.edgeCount - (C.N - n) + m = _
    rw [hE]
  rw [hLeq, hReq]
  omega

/-- The transposed circuit computes the transposed matrix. -/
theorem D_computes (C : Circuit n) (ρ : Fin m → Fin C.N) (A : BMat m n)
    (hρ : ∀ i, C.repr (ρ i) = A i) (hcol : ∀ j : Fin n, ∃ i : Fin m, A i j = true) :
    Computes (D C ρ) (fun i j => A j i) := by
  intro a
  have hca : C.inputVertex a ∈ C.cone ρ := inputVertex_mem_cone C ρ A hρ hcol a
  refine ⟨Dv C ρ ⟨C.inputVertex a, hca⟩, ?_⟩
  funext i
  -- D's comp i at Dv of (input a) = whether z i reaches it = whether (input a) reaches ρ i in C
  show (D C ρ).repr (Dv C ρ ⟨C.inputVertex a, hca⟩) i = A i a
  simp only [Circuit.repr]
  -- (D C ρ).Reach (inputVertex i) (Dv ...) ↔ C.Reach (input a) (ρ i)
  have hz : (D C ρ).inputVertex i = z C ρ i := (z_eq_inputVertex C ρ i).symm
  rw [hz]
  by_cases h : C.Reach (C.inputVertex a) (ρ i)
  · have lhs : (D C ρ).Reach (z C ρ i) (Dv C ρ ⟨C.inputVertex a, hca⟩) :=
      D_reach_of_reach C ρ i ⟨C.inputVertex a, hca⟩ h
    rw [if_pos lhs]
    -- A i a = true since C.reach gives repr true
    have hAi : A i a = true := by
      have h2 := congrFun (hρ i) a
      have : C.repr (ρ i) a = true := by simpa [Circuit.repr] using h
      rw [← h2]; exact this
    exact hAi.symm
  · have lhs : ¬ (D C ρ).Reach (z C ρ i) (Dv C ρ ⟨C.inputVertex a, hca⟩) := by
      intro hr
      rcases reach_of_D_reach C ρ i _ hr with heq | ⟨w, hw, hreach⟩
      · -- z i = Dv v : impossible since Dv index ≥ m but z i index < m
        have hlt : (Dv C ρ ⟨C.inputVertex a, hca⟩).1 < m := by rw [heq]; exact i.2
        have hge : m ≤ (Dv C ρ ⟨C.inputVertex a, hca⟩).1 := by
          show m ≤ m + (Kpos C ρ ⟨C.inputVertex a, hca⟩).1; omega
        omega
      · -- u = Dv w with w = input a, so C.Reach (input a) (ρ i)
        have hw' : w = ⟨C.inputVertex a, hca⟩ := (Dv_inj (C := C) (ρ := ρ) hw).symm
        rw [hw'] at hreach
        exact h hreach
    rw [if_neg lhs]
    have hAi : A i a = false := by
      have h2 := congrFun (hρ i) a
      have : C.repr (ρ i) a = false := by
        simp only [Circuit.repr] at h ⊢
        rw [if_neg h]
      rw [← h2]; exact this
    exact hAi.symm

end Circuit

/-! ### A trivial circuit, and the transposition principle -/

namespace Circuit

/-- The predecessor list of the `tt`-th non-input vertex of the star circuit: one copy of input
`j` for each `j` with `A tt j = true`.  Indexed on `Fin ((n + m) - n)` so it slots directly into
`star`. -/
noncomputable def starPreds {m : ℕ} (A : BMat m n) (t : Fin m) : List (Fin (n + m)) :=
  (List.finRange n).filterMap (fun j =>
    if A t j then some ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right n m)⟩ else none)

@[simp] theorem starPreds_mem_iff {m : ℕ} (A : BMat m n) (t : Fin m) (u : Fin (n + m)) :
    u ∈ starPreds A t ↔ ∃ (h : u.1 < n), A t ⟨u.1, h⟩ = true := by
  rw [starPreds, List.mem_filterMap]
  constructor
  · rintro ⟨j, _, hj⟩
    by_cases hAj : A t j
    · rw [if_pos hAj] at hj
      have hju : j.1 = u.1 := by have := congrArg Fin.val (Option.some.inj hj); simpa using this
      exact ⟨by rw [← hju]; exact j.2, by rw [show (⟨u.1, _⟩ : Fin n) = j from Fin.ext hju.symm]; exact hAj⟩
    · rw [if_neg hAj] at hj; exact absurd hj (by simp)
  · rintro ⟨hun, hA⟩
    exact ⟨⟨u.1, hun⟩, List.mem_finRange _, by rw [if_pos hA]⟩

theorem starPreds_mem_lt {m : ℕ} (A : BMat m n) (t : Fin m) {u : Fin (n + m)}
    (hu : u ∈ starPreds A t) : u.1 < n := (starPreds_mem_iff A t u).mp hu |>.1

/-- The star circuit: one non-input vertex per row `t`, taking the OR of the inputs `j` with
`A t j = true`. -/
noncomputable def star {m : ℕ} (A : BMat m n) (hrow : ∀ i, ∃ j, A i j = true) : Circuit n where
  N := n + m
  hN := Nat.le_add_right n m
  preds := fun tt => starPreds A ⟨tt.1, by have h := tt.2; omega⟩
  acyclic := by
    intro tt u hu
    have h1 : u.1 < n := starPreds_mem_lt A ⟨tt.1, by have := tt.2; omega⟩ hu
    have h2 := tt.2
    omega
  reduced := by
    intro tt
    obtain ⟨j, hj⟩ := hrow ⟨tt.1, by have := tt.2; omega⟩
    have hmem : (⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right n m)⟩ : Fin (n+m))
        ∈ starPreds A ⟨tt.1, by have := tt.2; omega⟩ := by
      rw [starPreds_mem_iff]; exact ⟨j.2, hj⟩
    exact List.length_pos_iff.mpr (by intro h; rw [h] at hmem; simp at hmem)

theorem star_N {m : ℕ} (A : BMat m n) (hrow : ∀ i, ∃ j, A i j = true) :
    (star A hrow).N = n + m := rfl

theorem star_N_sub {m : ℕ} (A : BMat m n) (hrow : ∀ i, ∃ j, A i j = true) :
    (star A hrow).N - n = m := by rw [star_N]; omega

/-- Edge from an input to the row gate `tt` (a non-input vertex) iff the row has `A t i`. -/
theorem star_edge_iff {m : ℕ} (A : BMat m n) (hrow : ∀ i, ∃ j, A i j = true) (t : Fin m)
    (i : Fin n) (ht : n + t.1 < (star A hrow).N)
    (htt : (⟨t.1, by have h := ht; rw [star_N] at h; omega⟩ : Fin ((star A hrow).N - n)).1 = t.1) :
    (star A hrow).Edge ((star A hrow).inputVertex i) ⟨n + t.1, ht⟩ ↔ A t i = true := by
  constructor
  · rintro ⟨s, p, hp, hidxs⟩
    have hsv : s.1 = t.1 := by
      have := congrArg Fin.val hidxs; simp only [Circuit.idx, Fin.val_mk] at this; omega
    -- s' : Fin m is the row
    have hpred : (star A hrow).preds s
        = starPreds A ⟨t.1, by have h := s.2; omega⟩ := by
      show starPreds A ⟨s.1, _⟩ = starPreds A ⟨t.1, _⟩
      congr 1; apply Fin.ext; exact hsv
    have hmem : (star A hrow).inputVertex i ∈ starPreds A ⟨t.1, by have h := s.2; omega⟩ := by
      rw [← hpred]; rw [← hp]; exact List.get_mem _ p
    obtain ⟨_, hA⟩ := (starPreds_mem_iff A ⟨t.1, by have h := s.2; omega⟩ _).mp hmem
    rwa [show (⟨(star A hrow).inputVertex i |>.1, _⟩ : Fin n) = i from Fin.ext rfl,
         show (⟨t.1, by have h := s.2; omega⟩ : Fin m) = t from Fin.ext rfl] at hA
  · intro hAi
    have hmem : (star A hrow).inputVertex i ∈ starPreds A t :=
      (starPreds_mem_iff A t ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n m)⟩).mpr
        ⟨i.2, by rw [show (⟨i.1, _⟩ : Fin n) = i from Fin.ext rfl]; exact hAi⟩
    -- move to preds of the non-input vertex
    have hmem' : (star A hrow).inputVertex i ∈
        (star A hrow).preds ⟨t.1, by have h := ht; rw [star_N] at h; omega⟩ := by
      show (star A hrow).inputVertex i ∈ starPreds A ⟨t.1, by have h := ht; rw [star_N] at h; omega⟩
      convert hmem using 3
    obtain ⟨p, hp⟩ := List.get_of_mem hmem'
    exact ⟨_, p, hp, by apply Fin.ext; simp [Circuit.idx]⟩

/-- Every predecessor of every gate in the star circuit is an input, so a path from `input i` is
trivial or a single edge. -/
theorem star_reach_iff {m : ℕ} (A : BMat m n) (hrow : ∀ i, ∃ j, A i j = true)
    (i : Fin n) (u : Fin (star A hrow).N) :
    (star A hrow).Reach ((star A hrow).inputVertex i) u ↔
      (u = (star A hrow).inputVertex i ∨ (star A hrow).Edge ((star A hrow).inputVertex i) u) := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with heq | ⟨c, hc, hstep⟩
    · exact Or.inl heq
    · right
      obtain ⟨s, p, hp, hidx⟩ := hstep
      have hclt : c.1 < n := by
        have hsm : s.1 < m := by
          have h := s.2
          have hsub : (star A hrow).N - n = m := star_N_sub A hrow
          omega
        have hget : ((star A hrow).preds s).get p ∈ (star A hrow).preds s := List.get_mem _ p
        have hmem : c ∈ starPreds A ⟨s.1, hsm⟩ := by
          rw [← hp]
          exact hget
        exact starPreds_mem_lt A ⟨s.1, hsm⟩ hmem
      have hc' : c = (star A hrow).inputVertex ⟨c.1, hclt⟩ := Fin.ext rfl
      rw [hc'] at hc
      have hci : (star A hrow).inputVertex ⟨c.1, hclt⟩ = (star A hrow).inputVertex i :=
        ((star A hrow).reach_eq_of_input hc).symm
      refine ⟨s, p, ?_, hidx⟩
      exact hp.trans ((hc') ▸ hci)
  · rintro (rfl | he)
    · exact (star A hrow).reach_refl _
    · exact (star A hrow).reach_step he

/-- The `t`-th row vertex of the star circuit represents row `t`. -/
theorem star_row_repr {m : ℕ} (A : BMat m n) (hrow : ∀ i, ∃ j, A i j = true) (t : Fin m)
    (ht : n + t.1 < (star A hrow).N) :
    (star A hrow).repr ⟨n + t.1, ht⟩ = A t := by
  classical
  funext i
  have hne : (⟨n + t.1, ht⟩ : Fin (star A hrow).N) ≠ (star A hrow).inputVertex i := by
    intro he; have := congrArg Fin.val he; simp only [Circuit.inputVertex, Fin.val_mk] at this
    have := i.2; omega
  have key : (star A hrow).Reach ((star A hrow).inputVertex i) ⟨n + t.1, ht⟩
      ↔ (star A hrow).Edge ((star A hrow).inputVertex i) ⟨n + t.1, ht⟩ := by
    rw [star_reach_iff A hrow i ⟨n + t.1, ht⟩, or_iff_right hne]
  have hedge : (star A hrow).Edge ((star A hrow).inputVertex i) ⟨n + t.1, ht⟩ ↔ A t i = true :=
    star_edge_iff A hrow t i ht rfl
  show (if (star A hrow).Reach ((star A hrow).inputVertex i) ⟨n + t.1, ht⟩ then true else false)
      = A t i
  by_cases hAi : A t i = true
  · rw [if_pos (key.mpr (hedge.mpr hAi)), hAi]
  · have hfi : A t i = false := by rw [Bool.not_eq_true] at hAi; exact hAi
    have hnr : ¬ (star A hrow).Reach ((star A hrow).inputVertex i) ⟨n + t.1, ht⟩ := by
      intro he; exact hAi (hedge.mp (key.mp he))
    rw [if_neg hnr, hfi]

/-- The star circuit computes its matrix. -/
theorem star_computes {n : ℕ} {m : ℕ} (A : BMat m n) (hrow : ∀ i, ∃ j, A i j = true) :
    Computes (star A hrow) A := by
  intro i
  exact ⟨⟨n + i.1, Nat.add_lt_add_left i.2 n⟩, star_row_repr A hrow i (Nat.add_lt_add_left i.2 n)⟩
end Circuit



/-- Every row is represented by some vertex of a computing circuit. -/
theorem exists_repr_of_computes (C : Circuit n) {m : ℕ} (A : BMat m n)
    (hC : Computes C A) : ∃ ρ : Fin m → Fin C.N, ∀ i, C.repr (ρ i) = A i := by
  classical
  choose ρ hρ using hC
  exact ⟨ρ, hρ⟩

/-- The transposition inequality for the linear complexity, in the equivalent-complexity model. -/
theorem minEquiv_transpose_add_le {m n : ℕ} (A : BMat m n)
    (hrow : ∀ i, ∃ j, A i j = true) (hcol : ∀ j, ∃ i, A i j = true) :
    linComplexity (fun i j => A j i) + n ≤ linComplexity A + m := by
  classical
  have hne : { k | ∃ C : Circuit n, C.equivComplexity = k ∧ Computes C A }.Nonempty :=
    ⟨_, Circuit.star A hrow, rfl, Circuit.star_computes A hrow⟩
  obtain ⟨C, hCeq, hCcomp⟩ := Nat.sInf_mem hne
  obtain ⟨ρ, hρ⟩ := exists_repr_of_computes C A hCcomp
  have hin : ∀ j : Fin n, C.inputVertex j ∈ C.cone ρ :=
    fun j => Circuit.inputVertex_mem_cone C ρ A hρ hcol j
  have hDcomp : Computes (Circuit.D C ρ) (fun i j => A j i) := Circuit.D_computes C ρ A hρ hcol
  have h1 : linComplexity (fun i j => A j i) ≤ (Circuit.D C ρ).equivComplexity :=
    Nat.sInf_le ⟨Circuit.D C ρ, rfl, hDcomp⟩
  have h2 : (Circuit.D C ρ).equivComplexity + n ≤ C.equivComplexity + m :=
    Circuit.D_equiv_add_le C ρ (Circuit.n_le_cone_card C ρ hin)
      (Circuit.N_le_Eout_add_cone C ρ hin)
  calc linComplexity (fun i j => A j i) + n
      ≤ (Circuit.D C ρ).equivComplexity + n := Nat.add_le_add_right h1 n
    _ ≤ C.equivComplexity + m := h2
    _ = linComplexity A + m := by
        rw [show C.equivComplexity = linComplexity A from hCeq]

/-- **The transposition principle** (equation (8) of the paper): for a Boolean matrix with no zero
row and no zero column, `C⁺(Aᵀ) + n = C⁺(A) + m`, i.e. `C⁺(Aᵀ) = C⁺(A) + m − n`. -/
theorem transpose_principle {m n : ℕ} (A : BMat m n)
    (hrow : ∀ i, ∃ j, A i j = true) (hcol : ∀ j, ∃ i, A i j = true) :
    linComplexity (fun i j => A j i) + n = linComplexity A + m := by
  have hrowT : ∀ i : Fin n, ∃ j : Fin m, (fun i j => A j i) i j = true := hcol
  have hcolT : ∀ j : Fin m, ∃ i : Fin n, (fun i j => A j i) i j = true := hrow
  have h1 := minEquiv_transpose_add_le A hrow hcol
  have h2 := minEquiv_transpose_add_le (fun i j => A j i) hrowT hcolT
  have e : (fun i j => (fun a b => A b a) j i) = A := rfl
  rw [e] at h2
  omega

end Lin
end ThreshMon

/-!
# Lemma 2 of Section 3: implicant preservation for `{∨, ∧}`-formulas

Section 3 of Sergeev's paper uses an elementary fact about implicants of monotone Boolean
functions.  A monomial `x_I = ∏_{i ∈ I} x_i` is an *implicant* of a function `f` when `f ≥ x_I`
as Boolean functions, i.e. `f x = true` for every assignment `x` with `x_i = true` for all `i ∈ I`.
For a *monotone* `f` this is equivalent to `f` being true on the characteristic vector `𝟙_I` of `I`,
which is the predicate `Contains f I` formalised below (`implicant_iff_contains`).

**Lemma 2.** Assume that a function `f` is expressed via a `{∨, ∧}`-formula whose atoms are
monotone functions `f₁, …, f_k`.

1. If none of the `fᵢ` contains the implicant `x_I`, then `f` also does not contain it.
2. If for every `fᵢ` either `fᵢ` does not contain `x_I` or `fᵢ` contains both `x_I` and `x_J`, then
   `f` satisfies `x_I → x_J` (`Contains f I → Contains f J`).
3. If `a ∈ I` and for every `fᵢ` either `fᵢ` does not contain `x_I` or `fᵢ` contains `x_{I∖{a}}`, then
   `x_I` is not a prime implicant of `f`.

The three assertions rest on the same observation: each relevant property is preserved by `∨` and
`∧`.  We encode "`f` is a `{∨, ∧}`-formula in the atoms `f₁, …, f_k`" by an inductive formula type
`Form n` whose atoms are arbitrary Boolean functions `(Fin n → Bool) → Bool`; a predicate on atoms is
threaded through the formula by `Form.AllAtoms`.
-/

set_option linter.unusedVariables false

namespace ThreshMon

/-- A Boolean vector on `n` coordinates. -/
abbrev BVec (n : ℕ) := Fin n → Bool

/-- The characteristic (indicator) vector of a finite set `I` of coordinates. -/
def bIndicator {n : ℕ} (I : Finset (Fin n)) : BVec n := fun j => decide (j ∈ I)

@[simp] theorem bIndicator_apply {n : ℕ} (I : Finset (Fin n)) (j : Fin n) :
    bIndicator I j = decide (j ∈ I) := rfl

/-- The indicator vector of `I` is pointwise below `x` exactly when all coordinates of `I` are
true in `x`. -/
theorem bIndicator_le_iff {n : ℕ} {I : Finset (Fin n)} {x : BVec n} :
    bIndicator I ≤ x ↔ ∀ j ∈ I, x j = true := by
  constructor
  · intro h j hj
    have h2 : bIndicator I j ≤ x j := h j
    have hjt : bIndicator I j = true := by simp [bIndicator_apply, hj]
    rw [hjt] at h2
    exact bool_le_true h2
  · intro h j
    rw [bool_le_iff]
    intro hbj
    have hj : j ∈ I := by simpa [bIndicator_apply] using hbj
    exact h j hj

/-! ### Implicants -/

/-- `f` contains the implicant `x_I`, evaluated on the characteristic vector of `I`.  For monotone
`f` this is equivalent to `f ≥ x_I` (see `implicant_iff_contains`). -/
def Contains {n : ℕ} (f : BVec n → Bool) (I : Finset (Fin n)) : Prop :=
  f (bIndicator I) = true

/-- `x_I` is an implicant of `f`: `f ≥ x_I` pointwise. -/
def Implicant {n : ℕ} (f : BVec n → Bool) (I : Finset (Fin n)) : Prop :=
  ∀ x, bIndicator I ≤ x → f x = true

/-- For a monotone function, "contains the implicant `x_I` at the indicator point" is the same as
"`f ≥ x_I` pointwise". -/
theorem implicant_iff_contains {n : ℕ} {f : BVec n → Bool} (hf : Monotone f)
    {I : Finset (Fin n)} : Implicant f I ↔ Contains f I := by
  constructor
  · intro h; exact h (bIndicator I) (le_refl _)
  · intro h x hx
    have hle : f (bIndicator I) ≤ f x := hf hx
    rw [h] at hle
    exact bool_le_true hle

/-- `x_I` is a prime implicant of `f`: it is an implicant, and no sub-monomial obtained by deleting
one variable (`b ∈ I`) is an implicant.  For monotone `f` this rules out every proper sub-monomial,
so it is the usual notion of prime implicant. -/
def PrimeImplicant {n : ℕ} (f : BVec n → Bool) (I : Finset (Fin n)) : Prop :=
  Implicant f I ∧ ∀ b ∈ I, ¬ Implicant f (I.erase b)

/-! ### `{∨, ∧}`-formulas -/

/-- A formal `{∨, ∧}`-formula whose atoms are arbitrary Boolean functions. -/
inductive Form (n : ℕ) where
  /-- an atom, an arbitrary Boolean function -/
  | atom : (BVec n → Bool) → Form n
  /-- a disjunction of two subformulas -/
  | or : Form n → Form n → Form n
  /-- a conjunction of two subformulas -/
  | and : Form n → Form n → Form n

namespace Form

/-- Evaluation of a formula at an assignment. -/
def eval {n : ℕ} : Form n → BVec n → Bool
  | atom g, x => g x
  | or a b, x => a.eval x || b.eval x
  | and a b, x => a.eval x && b.eval x

/-- `AllAtoms P e` holds when every atom of `e` satisfies the predicate `P`. -/
def AllAtoms {n : ℕ} (P : (BVec n → Bool) → Prop) : Form n → Prop
  | atom g => P g
  | or a b => a.AllAtoms P ∧ b.AllAtoms P
  | and a b => a.AllAtoms P ∧ b.AllAtoms P

/-- `AllAtoms` is monotone in the atom predicate. -/
theorem AllAtoms.imp {n : ℕ} {P Q : (BVec n → Bool) → Prop} (e : Form n)
    (h : e.AllAtoms P) (himp : ∀ g, P g → Q g) : e.AllAtoms Q := by
  induction e with
  | atom g => exact himp g h
  | or a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | and a b iha ihb => exact ⟨iha h.1, ihb h.2⟩

/-- Conjunction of two atom predicates. -/
theorem AllAtoms.and {n : ℕ} {P Q : (BVec n → Bool) → Prop} (e : Form n)
    (hP : e.AllAtoms P) (hQ : e.AllAtoms Q) : e.AllAtoms (fun g => P g ∧ Q g) := by
  induction e with
  | atom g => exact ⟨hP, hQ⟩
  | or a b iha ihb => exact ⟨iha hP.1 hQ.1, ihb hP.2 hQ.2⟩
  | and a b iha ihb => exact ⟨iha hP.1 hQ.1, ihb hP.2 hQ.2⟩

/-- A disjunction of monotone functions is monotone. -/
theorem monotone_eval_or {n : ℕ} {a b : Form n}
    (ha : Monotone a.eval) (hb : Monotone b.eval) : Monotone (or a b).eval := by
  intro x y hxy
  have h1 := ha hxy
  have h2 := hb hxy
  show (a.eval x || b.eval x) ≤ (a.eval y || b.eval y)
  cases ax : a.eval x <;> cases ay : a.eval y <;> cases bx : b.eval x <;> cases by' : b.eval y <;>
    simp_all

/-- A conjunction of monotone functions is monotone. -/
theorem monotone_eval_and {n : ℕ} {a b : Form n}
    (ha : Monotone a.eval) (hb : Monotone b.eval) : Monotone (and a b).eval := by
  intro x y hxy
  have h1 := ha hxy
  have h2 := hb hxy
  show (a.eval x && b.eval x) ≤ (a.eval y && b.eval y)
  cases ax : a.eval x <;> cases ay : a.eval y <;> cases bx : b.eval x <;> cases by' : b.eval y <;>
    simp_all

/-- If all atoms of a formula are monotone, so is its evaluation. -/
theorem monotone_eval {n : ℕ} (e : Form n) (h : e.AllAtoms (fun g => Monotone g)) :
    Monotone e.eval := by
  induction e with
  | atom g => exact h
  | or a b iha ihb =>
      obtain ⟨ha, hb⟩ := h
      exact monotone_eval_or (iha ha) (ihb hb)
  | and a b iha ihb =>
      obtain ⟨ha, hb⟩ := h
      exact monotone_eval_and (iha ha) (ihb hb)

end Form

/-- `Contains` for a formula's evaluation. -/
def FormContains {n : ℕ} (e : Form n) (I : Finset (Fin n)) : Prop :=
  Contains e.eval I

@[simp] theorem contains_or {n : ℕ} (a b : Form n) (I : Finset (Fin n)) :
    FormContains (Form.or a b) I ↔ FormContains a I ∨ FormContains b I := by
  unfold FormContains Contains
  cases ha : a.eval (bIndicator I) <;> cases hb : b.eval (bIndicator I) <;>
    simp [Form.eval, ha, hb]

@[simp] theorem contains_and {n : ℕ} (a b : Form n) (I : Finset (Fin n)) :
    FormContains (Form.and a b) I ↔ FormContains a I ∧ FormContains b I := by
  unfold FormContains Contains
  cases ha : a.eval (bIndicator I) <;> cases hb : b.eval (bIndicator I) <;>
    simp [Form.eval, ha, hb]

@[simp] theorem contains_atom {n : ℕ} (g : BVec n → Bool) (I : Finset (Fin n)) :
    FormContains (Form.atom g) I ↔ Contains g I :=
  Iff.rfl

/-! ### Lemma 2, assertion (i) -/

/-- **Lemma 2 (i).**  If no atom contains the implicant `x_I`, then the whole formula does not. -/
theorem lemma2_i {n : ℕ} (e : Form n) (I : Finset (Fin n))
    (h : e.AllAtoms (fun g => ¬ Contains g I)) : ¬ FormContains e I := by
  induction e with
  | atom g => exact h
  | or a b iha ihb =>
      obtain ⟨ha, hb⟩ := h
      intro hc
      rw [contains_or] at hc
      rcases hc with hc | hc
      · exact iha ha hc
      · exact ihb hb hc
  | and a b iha ihb =>
      obtain ⟨ha, hb⟩ := h
      intro hc
      rw [contains_and] at hc
      exact iha ha hc.1

/-! ### Lemma 2, assertion (ii) -/

/-- **Lemma 2 (ii).**  If every atom satisfies `x_I → x_J`, then the whole formula satisfies
`x_I → x_J`. -/
theorem lemma2_ii {n : ℕ} (e : Form n) (I J : Finset (Fin n))
    (h : e.AllAtoms (fun g => Contains g I → Contains g J)) :
    FormContains e I → FormContains e J := by
  induction e with
  | atom g => exact h
  | or a b iha ihb =>
      obtain ⟨ha, hb⟩ := h
      intro hc
      rw [contains_or] at hc ⊢
      rcases hc with hc | hc
      · exact Or.inl (iha ha hc)
      · exact Or.inr (ihb hb hc)
  | and a b iha ihb =>
      obtain ⟨ha, hb⟩ := h
      intro hc
      rw [contains_and] at hc ⊢
      exact ⟨iha ha hc.1, ihb hb hc.2⟩

/-! ### Lemma 2, assertion (iii) -/

/-- **Lemma 2 (iii), implicant form.**  If `a ∈ I` and every atom either fails to contain `x_I` or
contains `x_{I∖{a}}`, then the formula, whenever it contains `x_I`, also contains the smaller
implicant `x_{I∖{a}}`.  This is assertion (ii) with `J = I ∖ {a}`. -/
theorem lemma2_iii {n : ℕ} (e : Form n) {I : Finset (Fin n)} {a : Fin n}
    (h : e.AllAtoms (fun g => Contains g I → Contains g (I.erase a))) :
    FormContains e I → FormContains e (I.erase a) :=
  lemma2_ii e I (I.erase a) h

/-- **Lemma 2 (iii), prime-implicant form.**  Under the hypotheses of `lemma2_iii`, if moreover all
atoms are monotone, then `x_I` is not a prime implicant of the function computed by the formula. -/
theorem lemma2_iii_prime {n : ℕ} (e : Form n) {I : Finset (Fin n)} {a : Fin n} (ha : a ∈ I)
    (hmono : e.AllAtoms (fun g => Monotone g))
    (h : e.AllAtoms (fun g => Contains g I → Contains g (I.erase a))) :
    ¬ PrimeImplicant e.eval I := by
  intro hp
  have hIm : Implicant e.eval I := hp.1
  have hCont : FormContains e I := (implicant_iff_contains (Form.monotone_eval e hmono)).mp hIm
  have hCont' : FormContains e (I.erase a) := lemma2_iii e h hCont
  have hIm' : Implicant e.eval (I.erase a) :=
    (implicant_iff_contains (Form.monotone_eval e hmono)).mpr hCont'
  exact hp.2 a ha hIm'

/-! ### Implicant-form corollaries (faithful to the paper's `f ≥ x_I` phrasing) -/

/-- **Lemma 2 (i), implicant form.**  If all atoms are monotone and none of them has `x_I` as an
implicant, then `f` does not have `x_I` as an implicant. -/
theorem lemma2_i_implicant {n : ℕ} (e : Form n) (I : Finset (Fin n))
    (hmono : e.AllAtoms (fun g => Monotone g))
    (h : e.AllAtoms (fun g => ¬ Implicant g I)) : ¬ Implicant e.eval I := by
  intro hIm
  have hCont : FormContains e I := (implicant_iff_contains (Form.monotone_eval e hmono)).mp hIm
  have hnc : e.AllAtoms (fun g => ¬ Contains g I) :=
    Form.AllAtoms.imp e (Form.AllAtoms.and e hmono h) (fun g hg => by
      obtain ⟨hmg, hni⟩ := hg
      intro hc
      exact hni ((implicant_iff_contains hmg).mpr hc))
  exact lemma2_i e I hnc hCont

/-- **Lemma 2 (ii), implicant form.**  If all atoms are monotone and each atom satisfies
`x_I → x_J` on implicants, then so does `f`. -/
theorem lemma2_ii_implicant {n : ℕ} (e : Form n) (I J : Finset (Fin n))
    (hmono : e.AllAtoms (fun g => Monotone g))
    (h : e.AllAtoms (fun g => Implicant g I → Implicant g J)) :
    Implicant e.eval I → Implicant e.eval J := by
  intro hI
  have hmono' := Form.monotone_eval e hmono
  have hContI : FormContains e I := (implicant_iff_contains hmono').mp hI
  have hP : e.AllAtoms (fun g => Contains g I → Contains g J) :=
    Form.AllAtoms.imp e (Form.AllAtoms.and e hmono h) (fun g hg => by
      obtain ⟨hmg, hni⟩ := hg
      intro hc
      exact (implicant_iff_contains hmg).mp (hni ((implicant_iff_contains hmg).mpr hc)))
  have hContJ : FormContains e J := lemma2_ii e I J hP hContI
  exact (implicant_iff_contains hmono').mpr hContJ


end ThreshMon

/- =====  gate counting, Yao lower bound, bridge ===== -/

set_option linter.unusedVariables false

open Cslib.Circuits
namespace ThreshMon

/-! ### Gate counting on the CSLib monotone-circuit model -/

/-- Number of gates of a program whose operation satisfies `pred`. -/
def programOpCount {σ : Signature} {n : ℕ} (pred : σ.Op → Bool) :
    {g : ℕ} → Cslib.Circuits.Program σ n g → ℕ
  | _, .empty => 0
  | _, .gate p line => programOpCount pred p + (if pred line.op then 1 else 0)

/-- Number of gates of a circuit whose operation satisfies `pred`. -/
def circuitOpCount {σ : Signature} {n m : ℕ} (pred : σ.Op → Bool)
    (c : Cslib.Circuits.Circuit σ n m) : ℕ :=
  programOpCount pred c.program

theorem programOpCount_le_size {σ : Signature} {n g : ℕ} (pred : σ.Op → Bool)
    (p : Cslib.Circuits.Program σ n g) : programOpCount pred p ≤ g := by
  induction p with
  | empty => simp [programOpCount]
  | @gate gc p line ih =>
    simp only [programOpCount]
    have : (if pred line.op then 1 else 0) ≤ 1 := by split <;> simp
    omega

/-- Predicate isolating AND-gates of the monotone basis. -/
def isAnd : GateOp → Bool | .and => true | .or => false

/-- Predicate isolating OR-gates of the monotone basis. -/
def isOr : GateOp → Bool | .and => false | .or => true

theorem andAddOr (op : GateOp) :
    (if isAnd op then 1 else 0) + (if isOr op then 1 else 0) = 1 := by
  cases op <;> rfl

theorem programOpCount_add {n g : ℕ} (p : Cslib.Circuits.Program signature n g) :
    programOpCount isAnd p + programOpCount isOr p = g := by
  induction p with
  | empty => simp [programOpCount]
  | @gate gc p line ih =>
    simp only [programOpCount, ← ih]
    have := andAddOr line.op
    omega

/-- The size (gate count) of a circuit splits into its AND-gate and OR-gate counts. -/
theorem size_eq_and_add_or {n m : ℕ} (c : Cslib.Circuits.Circuit signature n m) :
    c.size = circuitOpCount isAnd c + circuitOpCount isOr c := by
  have := programOpCount_add c.program
  unfold circuitOpCount
  omega

end ThreshMon


/-!
# Yao's lower bound `C∨(T_n^2) ≥ 2n − 4` (Wegener, Theorem 3.1(ii))

Every monotone `{∧,∨}`-circuit computing the threshold-two function `T_n^2` uses at least
`2n − 4` OR-gates.  This file formalises Wegener's *elimination method* (pp. 154–155).

We work with a flat wire model `BCirc`: wires `0..n-1` are the inputs and wire `n+g` is the
output of the `g`-th gate, gates being stored in topological order.

## Proof outline

Fix a circuit `C` computing `T_n^2`.  Restricting `x_i = 0` *eliminates* every OR-gate that has an
argument forced to `0` on the subcube `x_i = 0` (such an OR-gate collapses to its other argument or
to `0`); the surviving circuit computes `T_{n-1}^2` and has `#OR(C) − Kval C i` OR-gates.  Strong
induction on `n` then reduces the bound to the combinatorial fact `∃ i, Kval C i ≥ 2`.

## Contents (complete, axiom-clean)

* the flat wire model `BCirc`, its evaluation `evW`/`beval`, prefix stability of the fold
  (`foldl_step_getD_prefix`), gate unfolding (`evW_gate`) and **monotonicity** (`evW_mono`);
* the restriction fold `RSt.step`/`RSt.init`/`runSt` and its correctness invariant `Inv`
  (`step_inv`, `Inv_init`, `runSt_inv`): processing gates never changes the value of a live wire
  (`newEv`), kills dead wires, and the built circuit stays well-formed (`step_wf`);
* `weight_ins`/`threshold_ins` showing `threshold n k (ins i y) = threshold (n-1) k y`;
* `runSt_computes`: the restricted circuit computes `T_{n-1}^2` (whenever the output wire is live);
* the OR-count bookkeeping `orCount`, `stepOr`, `Kval` and `orCount_top`:
  `#OR(restricted) = #OR(C) − Kval C i`.

## Verified combinatorial lower bounds

* `Kval C i ≥ 1` for **every** input `i` of a circuit computing `T_n^2` (`n ≥ 3`): via cone-locality
  (`evW_congr_cone`), the frontier lemma `exists_bad_or`, and `inCone_out_of_computes` (the output is in
  every input's dependency cone because `T_n^2` depends on every variable).  Hence `Σ_i Kval C i ≥ n`.
* the double count `sum_Kval_eq`: `Σ_i Kval C i = Σ_{OR g} |D(g.1) ∪ D(g.2)|`, where `D(w) = Dset C w`
  is the set of inputs `i` at which wire `w` is `false`.
* `Kval_two_of_shared`: if two distinct OR gates share an input in their `D`-unions then `Kval ≥ 2`.
* the first-AND structural lemmas `Dset_and_inputs` (the `x_p ∧ x_q` wire has `D`-set `{p,q}`),
  `and_reader_covers` (any OR gate reading that AND-wire covers `p` and `q`), and `frontier_bad_or`.

## The first gate (topological / straight-line-program view)

Gates are stored in topological order, as in CSlib's `Program`/`Line`.  Hence the very first gate
reads only variables.  This is Wegener's structural starting point ("the first gate has
predecessors that are different variables"), and it is the longest-chain fact in disguise: the
second node of a longest input-to-output chain is a gate all of whose inputs are variables.

## Wegener's outdegree step (proved)

Wegener's key structural fact, the "outdegree ≥ 2" step of p.155:
if the input `a` feeds a gate `g0` whose *other* argument is a distinct input `b`, then `a` cannot be
read *only* by `g0`.  Otherwise `x_a` is a "private" input: the whole circuit value is determined by
the inputs off `a` together with the single value at `g0`'s wire (`evW_eq_of_only`), and one then
finds two assignments that agree off `a`, give the same `g0`-value, yet differ in `T_n^2`
(the constant-weight `{a,c}` vs `{c}` construction, or the `{a,b}` vs `{b}` one) — a contradiction.

* `evW_eq_of_only` — locality: if `a` feeds only gate `g0`, two inputs agreeing off `a` and giving the
  same `g0`-value agree on *every* wire at or beyond `n`.
* `not_only_reader` — **Wegener's outdegree step**: `a`, an argument of `g0` with the other argument a
  distinct input, is read by some gate other than `g0`.
* `arg_has_other_reader` — the `∃`-form of the above.
* supporting `out_ge_n` (the output is a gate wire), the weight helpers `weight_two`/`weight_one`,
  and `exists_third`.

## Combinatorial lemma `∃ i, 2 ≤ Kval C i` — status

It proves the constituent lemmas and the **∨-gate-0 case** in full:

* `InCone.trans1` — transitivity of forward reachability;
* `exists_badOr_ge` — a frontier bad-OR found from a dead wire, with a wire-index lower bound;
* `second_badOr` — an in-cone reader `h ≠ 0` of an input `a` yields a bad-OR `H` covering `a` with
  `H ≠ 0` (combining the two preceding lemmas with `out_live` and `gate_dead_arg_isBad`);
* `Kval_one_unique` — `Kval i = 1` pins down a unique OR gate covering `i`;
* `two_le_filter_length_of_pos` / `Kval_ge_two_of_two_pos` — two *distinct positions* that are bad-ORs
  give `2 ≤ Kval i` (handles duplicate gate values that defeat `Kval_two_of_shared`);
* `beval_indep_of_single` — Wegener's locality/independence step: if every reader of `a` other than
  `g0` fails to reach the output, two points agreeing off `a` and at wire `n+g0` give the same output;
* `exists_incone_reader_of_gate0` — gate 0 (distinct input args `a, b`) has an in-cone reader `h ≠ 0`
  of `a`, obtained by the `{a,c}`-vs-`{c}` (resp. `{a,b}`-vs-`{b}`) constant-weight
  contradiction of `not_only_reader` fed through `beval_indep_of_single`;
* `or_gate0_arg_kval_two` — **∨-gate-0 case**: if gate 0 is an ∨-gate reading distinct inputs `a, b`
  then `2 ≤ Kval C a` (gate 0 is itself a bad-OR for `a`, `second_badOr` supplies a second one at a
  distinct position);
* `comb_or_gate0` — the composed statement `∃ i, 2 ≤ Kval C i` when gate 0 is an ∨-gate on distinct
  inputs.

## Reduction to the least *useful* gate, and the remaining ∧ case

Wegener's `G` is not literally "gate 0" but the first gate whose output reaches the output ("useful").  
We generalise the whole ∨-case to this setting:
`least_useful_args_inputs` (the least useful gate reads only input variables),
`exists_incone_reader_of_useful` (its argument has an in-cone reader `h` with `g < h`, by the same
independence contradiction as `exists_incone_reader_of_gate0`), `second_badOrG`/`or_gate_arg_kval_two`
(a ∨-gate at `g` with an in-cone reader `h > g` has `2 ≤ Kval` of its argument), and `comb_or_useful`
— if the least useful gate is a ∨-gate on distinct inputs then `∃ i, 2 ≤ Kval C i`.

When that least useful gate is an **∧-gate** on distinct inputs `a, b`, its wire `n+g` is dead at
`u_a` and `u_b`, has `D(n+g) = {a, b}`, and reaches the output.  We` now prove the two
genuine structural engines of Wegener's remaining `∧`/`I,J` analysis, both axiom-clean:

* `succ_gate` — if `v` reaches `t ≠ v`, some gate reads `v` and its output still reaches `t`;
* `exists_or_covers_both` — **both-dead frontier:** if a wire `w` is dead at `u_a` and `u_b`, reaches
  the output, and the output is live at `u_a`, then some `∨`-gate has *both* arguments dead at `u_a`
  and `u_b` (so it is a bad-OR for both `a` and `b` at once).  This is proved by walking the cone from
  `w` to the output with a strong induction on `out − w`: the first gate that breaks `b`-deadness can
  only be a `∨`-gate whose fed argument is still dead for both inputs;
* `least_useful_and_or_covers_both` — the ∧-gate instantiation: at the least useful `∧`-gate on
  distinct `a, b` there is an `∨`-gate covering both `a` and `b`;
* `beval_indep_of_cut` — the general **cut-independence** engine generalising `beval_indep_of_single`:
  if two points agree off `a` and at a *cut* wire `w0` (every `a`-descendant argument of a downstream
  gate is itself downstream of `w0`), then they agree at the output.

Wegener's finishing `I,J` step splits on the unique bad-OR `H` of `a`: if `a` reaches both
predecessors of `H` a second bad-OR appears downstream (`exists_badOr_ge`, sharpened to
`exists_badOr_ge_live`/`kval_two_of_frontier_dead` for the case the frontier `∨`-gate is itself dead
at `a`), and if `a` reaches exactly one predecessor the output becomes independent of `x_a` after
killing the other (`res_J` substitution, fed through `beval_indep_of_cut`) — contradicting that
`T_n^2` depends on `a`.

The **AND-cone / “first ∨-gate” engine** (`AndReach`, `AndReach.dead`, `andReach_or_isBadOr`,
`Kval_two_of_andReach_pair`, `not_andReach_out`, `exists_first_or`, `comb_of_andReach_pair`) reduces
the whole `∧`-case to one combinatorial count: at the least useful `∧`-gate on distinct `a, b`, one of
`a, b` has **two** distinct `∨`-gates reading its `∧`-cone (`|Fa| ≥ 2 ∨ |Fb| ≥ 2`), which
`comb_of_andReach_pair` turns into `∃ i, 2 ≤ Kval C i`.  The rare `|Fa| = 1` sub-case (where the
`∨`-first-gate of `a` is a “merge” gate the other input `b` re-uses) is handled by Wegener's `res_J`
argument: `andReach_other_of_caseB` (the `x_j` ∧-path, derived from
usefulness of the least useful gate) together with the separation engine `hsep_of_caseB` /
`caseB_contra_sep`.

**Completion.**  `comb_all : ∃ i, 2 ≤ Kval C i` for every `T_n^2`-circuit
(`n ≥ 3`), by strong induction on the number of useful gates (`ucount`).  Distinct-argument least
useful gates are closed by `comb_of_least_useful`; buffer gates `(a,a)` are contracted away by
`redirect` (`redirect_evW`, `redirect_Kval`, `ucount_redirect_lt`, `comb_of_redirect`).  Feeding
`comb_all` into `yao_bound_assuming` gives the unconditional lower bound `yao_bound :
2 * n - 4 ≤ orCount C.gates`, i.e. Wegener's Theorem 3.1(ii) `C∨(T_n^2) ≥ 2n − 4`.

-/


set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

open Cslib.Circuits
namespace ThreshMon
namespace Yao

/-! ### Monotone binary gates -/

/-- Apply a monotone binary gate to two `Bool` values. -/
def gapp : GateOp → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or,  a, b => a || b

@[simp] theorem gapp_and (a b : Bool) : gapp .and a b = (a && b) := rfl
@[simp] theorem gapp_or (a b : Bool) : gapp .or a b = (a || b) := rfl

/-- Monotonicity of `gapp` in both arguments. -/
theorem gapp_mono (op : GateOp) {a a' b b' : Bool} (ha : a ≤ a') (hb : b ≤ b') :
    gapp op a b ≤ gapp op a' b' := by
  cases op <;> simp only [gapp] <;> (cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all)

/-- Pointwise `≤` on `Bool` lists (with `false` default), i.e. `l ⊆ l'` coordinatewise. -/
def ListLE (l l' : List Bool) : Prop := ∀ j, l.getD j false ≤ l'.getD j false

/-! ### The flat circuit model -/

/-- A monotone fan-in-2 circuit over `n` inputs.  Wires are numbered `0..n-1` (inputs) and
`n+g` (the output of the `g`-th gate); gates are in topological order. -/
structure BCirc (n : ℕ) where
  /-- The gates in topological order, as `(op, arg₁, arg₂)` with argument wire indices. -/
  gates : List (GateOp × ℕ × ℕ)
  /-- The output wire. -/
  out : ℕ

namespace BCirc

variable {n : ℕ}

/-- Well-formedness: each gate argument is a strictly earlier wire, and the output is a wire. -/
def WF (C : BCirc n) : Prop :=
  (∀ (g : ℕ) (hg : g < C.gates.length),
      (C.gates.get ⟨g, hg⟩).2.1 < n + g ∧ (C.gates.get ⟨g, hg⟩).2.2 < n + g) ∧
  C.out < n + C.gates.length

/-- The list of input wire values. -/
def inputs (x : Fin n → Bool) : List Bool := (List.finRange n).map (fun i => x i)

@[simp] theorem inputs_length (x : Fin n → Bool) : (inputs x).length = n := by simp [inputs]

theorem inputs_getD' {x : Fin n → Bool} {j : ℕ} (hj : j < n) :
    (inputs x).getD j false = x ⟨j, hj⟩ := by
  unfold inputs
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hj)]
  simp

/-- One fold step: append the value of one gate. -/
def step (acc : List Bool) (g : GateOp × ℕ × ℕ) : List Bool :=
  acc ++ [gapp g.1 (acc.getD g.2.1 false) (acc.getD g.2.2 false)]

/-- The list of all wire values (inputs followed by gate outputs). -/
def valList (C : BCirc n) (x : Fin n → Bool) : List Bool := C.gates.foldl step (inputs x)

/-- The value of wire `w` (default `false` when out of range). -/
def evW (C : BCirc n) (x : Fin n → Bool) (w : ℕ) : Bool := (valList C x).getD w false

/-- The circuit output. -/
def beval (C : BCirc n) (x : Fin n → Bool) : Bool := (valList C x).getD C.out false

theorem foldl_step_length (acc : List Bool) (L : List (GateOp × ℕ × ℕ)) :
    (L.foldl step acc).length = acc.length + L.length := by
  induction L generalizing acc with
  | nil => simp [List.foldl]
  | cons g t ih =>
    rw [List.foldl_cons, ih]
    show (step acc g).length + t.length = acc.length + (g :: t).length
    simp [step, List.length_append]; omega

theorem valList_length (C : BCirc n) (x : Fin n → Bool) :
    (valList C x).length = n + C.gates.length := by
  simp [valList, foldl_step_length, inputs_length]

/-- Reading a wire after processing further gates does not change its value. -/
theorem foldl_step_getD_prefix (acc : List Bool) (L : List (GateOp × ℕ × ℕ))
    (w : ℕ) (hw : w < acc.length) :
    (L.foldl step acc).getD w false = acc.getD w false := by
  induction L generalizing acc with
  | nil => rfl
  | cons g t ih =>
    rw [List.foldl_cons]
    have hlen : w < (step acc g).length := by
      simp only [step, List.length_append, List.length_singleton]; omega
    rw [ih (acc := step acc g) hlen]
    rw [show step acc g = acc ++ [gapp g.1 (acc.getD g.2.1 false) (acc.getD g.2.2 false)] from rfl]
    rw [List.getD_append _ _ _ _ hw]

/-- One restricted step preserves the pointwise order on value lists. -/
theorem step_LE {acc acc' : List Bool} (hlen : acc.length = acc'.length)
    (h : ListLE acc acc') (g : GateOp × ℕ × ℕ) : ListLE (step acc g) (step acc' g) := by
  intro j
  unfold step
  by_cases hj : j < acc.length
  · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ (by rw [← hlen]; exact hj)]
    exact h j
  · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_lt hj),
        List.getD_append_right _ _ _ _ (by rw [← hlen]; exact Nat.le_of_not_lt hj)]
    have hgal : acc.getD g.2.1 false ≤ acc'.getD g.2.1 false := h g.2.1
    have hgbl : acc.getD g.2.2 false ≤ acc'.getD g.2.2 false := h g.2.2
    have hmono := gapp_mono g.1 hgal hgbl
    have e1 : ([gapp g.1 (acc.getD g.2.1 false) (acc.getD g.2.2 false)] : List Bool).getD (j - acc.length) false
        = if j - acc.length = 0 then gapp g.1 (acc.getD g.2.1 false) (acc.getD g.2.2 false) else false := by
      cases j - acc.length <;> simp
    have e2 : ([gapp g.1 (acc'.getD g.2.1 false) (acc'.getD g.2.2 false)] : List Bool).getD (j - acc'.length) false
        = if j - acc'.length = 0 then gapp g.1 (acc'.getD g.2.1 false) (acc'.getD g.2.2 false) else false := by
      cases j - acc'.length <;> simp
    rw [e1, e2]
    by_cases hz : j - acc.length = 0
    · rw [if_pos hz, if_pos (by omega)]; exact hmono
    · rw [if_neg hz, if_neg (by omega)]

/-- The fold preserves the pointwise order on value lists. -/
theorem foldl_step_LE {acc acc' : List Bool} (hlen : acc.length = acc'.length) (h : ListLE acc acc')
    (L : List (GateOp × ℕ × ℕ)) : ListLE (L.foldl step acc) (L.foldl step acc') := by
  induction L generalizing acc acc' with
  | nil => exact h
  | cons g t ih =>
    apply ih
    · simp only [step, List.length_append, List.length_singleton]; omega
    · exact step_LE hlen h g

theorem inputs_LE {x x' : Fin n → Bool} (h : ∀ k, x k ≤ x' k) : ListLE (inputs x) (inputs x') := by
  intro j
  by_cases hj : j < n
  · rw [inputs_getD' hj, inputs_getD' hj]; exact h _
  · rw [List.getD_eq_default _ _ (by simp [inputs]; omega),
        List.getD_eq_default _ _ (by simp [inputs]; omega)]

/-- **Monotonicity:** a pointwise-smaller input yields a pointwise-smaller wire value. -/
theorem evW_mono (C : BCirc n) {x x' : Fin n → Bool} (h : ∀ k, x k ≤ x' k) (w : ℕ) :
    evW C x w ≤ evW C x' w := by
  unfold evW valList
  apply foldl_step_LE
  · simp [inputs]
  · exact inputs_LE h

/-- Split a list at position `g`. -/
theorem exists_split (l : List (GateOp × ℕ × ℕ)) (g : ℕ) (hg : g < l.length) :
    ∃ pre gt post, l = pre ++ gt :: post ∧ pre.length = g := by
  induction l generalizing g with
  | nil => simp at hg
  | cons h t ih =>
    cases g with
    | zero => exact ⟨[], h, t, by simp⟩
    | succ g' =>
      have hg' : g' < t.length := by simpa using hg
      obtain ⟨pre, gt, post, heq, hlen⟩ := ih g' hg'
      exact ⟨h :: pre, gt, post, by simp [heq], by simp [hlen]⟩

/-- The `g`-th entry of a list split at `g`. -/
theorem get_split {l : List (GateOp × ℕ × ℕ)} {g : ℕ} (hg : g < l.length)
    {pre : List (GateOp × ℕ × ℕ)} {gt : GateOp × ℕ × ℕ} {post : List (GateOp × ℕ × ℕ)}
    (heq : l = pre ++ gt :: post) (hlen : pre.length = g) : l.get ⟨g, hg⟩ = gt := by
  subst heq; subst hlen
  simp only [List.get_eq_getElem, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem_cons_zero]

/-- A wire value depends only on the prefix before its gate. -/
theorem evW_split (C : BCirc n) (x : Fin n → Bool) (g : ℕ)
    (gt : GateOp × ℕ × ℕ) (pre post : List (GateOp × ℕ × ℕ))
    (heq : C.gates = pre ++ gt :: post) (hlen : pre.length = g)
    {w : ℕ} (hw : w < n + g) :
    evW C x w = (pre.foldl step (inputs x)).getD w false := by
  unfold evW valList
  rw [heq, List.foldl_append, List.foldl_cons]
  have hpre_len : (pre.foldl step (inputs x)).length = n + g := by
    rw [foldl_step_length, inputs_length, hlen]
  set A := pre.foldl step (inputs x) with hA
  have hstep : step A gt = A ++ [gapp gt.1 (A.getD gt.2.1 false) (A.getD gt.2.2 false)] := rfl
  have hwlen : w < (step A gt).length := by rw [hstep]; simp [hpre_len]; omega
  rw [foldl_step_getD_prefix (acc := step A gt) (L := post) w hwlen]
  rw [hstep, List.getD_append _ _ _ _ (by rw [hpre_len]; exact hw)]

/-- **Gate unfolding** for a gate given by an explicit split. -/
theorem evW_gate_aux (C : BCirc n) (hC : C.WF) (x : Fin n → Bool) (g : ℕ) (hg : g < C.gates.length)
    (gt : GateOp × ℕ × ℕ) (pre post : List (GateOp × ℕ × ℕ))
    (heq : C.gates = pre ++ gt :: post) (hlen : pre.length = g) :
    evW C x (n + g) = gapp gt.1 (evW C x gt.2.1) (evW C x gt.2.2) := by
  have hwf := hC.1 g hg
  rw [get_split hg heq hlen] at hwf
  set A := pre.foldl step (inputs x) with hAdef
  have hpre_len : A.length = n + g := by rw [hAdef, foldl_step_length, inputs_length, hlen]
  have harg1 : evW C x gt.2.1 = A.getD gt.2.1 false :=
    evW_split C x g gt pre post heq hlen hwf.1
  have harg2 : evW C x gt.2.2 = A.getD gt.2.2 false :=
    evW_split C x g gt pre post heq hlen hwf.2
  have hval : evW C x (n + g) = (step A gt).getD (n + g) false := by
    have hle : n + g < (step A gt).length := by
      rw [show step A gt = A ++ [gapp gt.1 (A.getD gt.2.1 false) (A.getD gt.2.2 false)] from rfl]
      simp [hpre_len]
    unfold evW valList
    rw [heq, List.foldl_append, List.foldl_cons]
    rw [foldl_step_getD_prefix (acc := step A gt) (L := post) (n+g) hle]
  rw [hval, harg1, harg2]
  show (step A gt).getD (n+g) false = gapp gt.1 (A.getD gt.2.1 false) (A.getD gt.2.2 false)
  rw [show step A gt = A ++ [gapp gt.1 (A.getD gt.2.1 false) (A.getD gt.2.2 false)] from rfl]
  rw [List.getD_append_right A _ false (n+g) (le_of_eq hpre_len)]
  rw [hpre_len, Nat.sub_self]
  rfl

/-- **Gate unfolding:** the value of the wire carrying gate `g`'s output. -/
theorem evW_gate (C : BCirc n) (hC : C.WF) (x : Fin n → Bool) (g : ℕ) (hg : g < C.gates.length) :
    evW C x (n + g) = gapp (C.gates.get ⟨g, hg⟩).1
      (evW C x (C.gates.get ⟨g, hg⟩).2.1) (evW C x (C.gates.get ⟨g, hg⟩).2.2) := by
  obtain ⟨pre, gt, post, heq, hlen⟩ := exists_split C.gates g hg
  rw [evW_gate_aux C hC x g hg gt pre post heq hlen, get_split hg heq hlen]

/-- Appending a gate does not change the value of any earlier wire. -/
theorem evW_append_prefix (C : BCirc n) (x : Fin n → Bool) (g : GateOp × ℕ × ℕ)
    (w : ℕ) (hw : w < n + C.gates.length) :
    evW (⟨C.gates ++ [g], 0⟩ : BCirc n) x w = evW C x w := by
  unfold evW valList
  rw [List.foldl_append, List.foldl_cons]
  have hlen : (C.gates.foldl step (inputs x)).length = n + C.gates.length := valList_length C x
  rw [foldl_step_getD_prefix (acc := step (C.gates.foldl step (inputs x)) g) (L := []) w
    (by rw [show (step (C.gates.foldl step (inputs x)) g).length = (C.gates.foldl step (inputs x)).length + 1 from by simp [step]]; omega)]
  rw [show step (C.gates.foldl step (inputs x)) g = (C.gates.foldl step (inputs x)) ++ [gapp g.1 ((C.gates.foldl step (inputs x)).getD g.2.1 false) ((C.gates.foldl step (inputs x)).getD g.2.2 false)] from rfl]
  rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hw)]

/-- Appending a gate leaves earlier wire values unchanged (gate-list form). -/
theorem evW_newg_append (gl : List (GateOp × ℕ × ℕ)) (g : GateOp × ℕ × ℕ) {N : ℕ}
    (y : Fin N → Bool) (v : ℕ) (hv : v < N + gl.length) :
    evW (⟨gl ++ [g], 0⟩ : BCirc N) y v = evW (⟨gl,0⟩ : BCirc N) y v :=
  evW_append_prefix (⟨gl,0⟩ : BCirc N) y g v hv

theorem inputs_all_true (n : ℕ) :
    ∀ j, j < n → (inputs (fun _ : Fin n => true)).getD j false = true := by
  intro j hj
  rw [inputs_getD' hj]

theorem fold_all_true (L : List (GateOp × ℕ × ℕ)) (acc : List Bool)
    (hacc : ∀ j, j < acc.length → acc.getD j false = true)
    (hwf : ∀ (g : ℕ) (hg : g < L.length),
      (L.get ⟨g, hg⟩).2.1 < acc.length + g ∧ (L.get ⟨g, hg⟩).2.2 < acc.length + g) :
    ∀ j, j < (L.foldl step acc).length → (L.foldl step acc).getD j false = true := by
  induction L generalizing acc with
  | nil => intro j hj; simpa using hacc j hj
  | cons g t ih =>
    intro j hj
    have hstep : step acc g = acc ++ [gapp g.1 (acc.getD g.2.1 false) (acc.getD g.2.2 false)] := rfl
    have hacc' : ∀ j, j < (step acc g).length → (step acc g).getD j false = true := by
      intro j' hj'
      rw [hstep, List.length_append, List.length_singleton] at hj'
      by_cases h : j' < acc.length
      · rw [hstep, List.getD_append _ _ _ _ h]; exact hacc j' h
      · have h0 : j' - acc.length = 0 := by omega
        rw [hstep, List.getD_append_right _ _ _ _ (Nat.le_of_not_lt h), h0]
        simp only [List.getD_cons_zero]
        have hb := hwf 0 (by simp)
        rw [show ((g::t).get ⟨0, by simp⟩) = g from List.get_cons_zero] at hb
        rw [hacc g.2.1 (by omega), hacc g.2.2 (by omega)]
        cases g.1 <;> rfl
    have hwf' : ∀ (g' : ℕ) (hg' : g' < t.length),
        (t.get ⟨g', hg'⟩).2.1 < (step acc g).length + g' ∧
        (t.get ⟨g', hg'⟩).2.2 < (step acc g).length + g' := by
      intro g' hg'
      have h := hwf (g'+1) (by simpa using hg')
      rw [show ((g::t).get ⟨g'+1, by simpa using hg'⟩) = t.get ⟨g', hg'⟩ from List.get_cons_succ] at h
      rw [hstep, List.length_append, List.length_singleton]
      constructor
      · have := h.1; omega
      · have := h.2; omega
    rw [List.foldl_cons]
    exact ih (step acc g) hacc' hwf' j hj

theorem evW_all_true {n : ℕ} (C : BCirc n) (hC : C.WF) {w : ℕ}
    (hw : w < n + C.gates.length) :
    evW C (fun _ => true) w = true := by
  unfold evW valList
  apply fold_all_true C.gates (inputs (fun _ => true))
  · intro j hj
    rw [inputs_length] at hj
    exact inputs_all_true n j hj
  · intro g hg
    have := hC.1 g hg
    rw [inputs_length]
    exact this
  · rw [foldl_step_length, inputs_length]; exact hw



end BCirc

open Cslib.Circuits
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

/-- New input index of old input `k` (deleting coordinate `i`). -/
def projIdx {n : ℕ} (i : Fin n) (k : ℕ) : ℕ := if k < i.1 then k else k - 1
theorem projIdx_lt {n : ℕ} (i : Fin n) {k : ℕ} (hk : k < n) (hne : k ≠ i.1) :
    projIdx i k < n - 1 := by unfold projIdx; split <;> omega

/-- Insert a `false` at coordinate `i`. -/
def ins {n : ℕ} (i : Fin n) (y : Fin (n - 1) → Bool) : Fin n → Bool :=
  fun k => if h : k.1 = i.1 then false else y ⟨projIdx i k.1, projIdx_lt i k.2 h⟩
theorem ins_self {n : ℕ} (i : Fin n) (y : Fin (n - 1) → Bool) : ins i y i = false := by unfold ins; simp

/-- Restriction fold state. -/
structure RSt where
  newg : List (GateOp × ℕ × ℕ)
  /-- `rep[w]` = new wire for original wire `w`, or `none` if dead in the new circuit. -/
  rep : List (Option ℕ)
namespace RSt
variable {n : ℕ}

def repAt (s : RSt) (w : ℕ) : Option ℕ := s.rep.getD w none

def step (n : ℕ) (s : RSt) (g : GateOp × ℕ × ℕ) : RSt :=
  match g.1, s.repAt g.2.1, s.repAt g.2.2 with
  | .and, some p, some q => { newg := s.newg ++ [(.and, p, q)], rep := s.rep ++ [some ((n-1) + s.newg.length)] }
  | .and, _, _          => { newg := s.newg, rep := s.rep ++ [none] }
  | .or, some p, some q => { newg := s.newg ++ [(.or, p, q)], rep := s.rep ++ [some ((n-1) + s.newg.length)] }
  | .or, some p, none   => { newg := s.newg, rep := s.rep ++ [some p] }
  | .or, none, some q   => { newg := s.newg, rep := s.rep ++ [some q] }
  | .or, none, none     => { newg := s.newg, rep := s.rep ++ [none] }

/-- Initial state at input count `n`, deleting coordinate `i`.  `rep` is over the `n` inputs. -/
def init (n : ℕ) (i : Fin n) : RSt :=
  { newg := [], rep := List.ofFn (fun k : Fin n => if k = i then none else some (projIdx i k.1)) }

theorem init_rep_len (i : Fin n) : (init n i).rep.length = n := by simp [init, List.length_ofFn]

theorem init_rep_live {i : Fin n} {k : ℕ} (hk : k < n) (hne : k ≠ i.1) :
    (init n i).rep.getD k none = some (projIdx i k) := by
  have hlen : k < (init n i).rep.length := by rw [init_rep_len]; exact hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp only [init, List.getElem_ofFn, Fin.ext_iff, hne, ite_false, Option.getD_some]

theorem init_rep_dead {i : Fin n} {k : ℕ} (hk : k < n) (heq : k = i.1) :
    (init n i).rep.getD k none = none := by
  have hlen : k < (init n i).rep.length := by rw [init_rep_len]; exact hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp only [init, List.getElem_ofFn, Fin.ext_iff, heq, ite_true, Option.getD_some]

theorem repAt_init_live {i : Fin n} {k : ℕ} (hk : k < n) (hne : k ≠ i.1) :
    (init n i).repAt k = some (projIdx i k) := init_rep_live hk hne
theorem repAt_init_dead {i : Fin n} {k : ℕ} (hk : k < n) (heq : k = i.1) :
    (init n i).repAt k = none := init_rep_dead hk heq
def newEv (s : RSt) {n : ℕ} (y : Fin (n-1) → Bool) (v : ℕ) : Bool :=
  BCirc.evW (⟨s.newg, 0⟩ : BCirc (n-1)) y v

def nev {n : ℕ} (gl : List (GateOp × ℕ × ℕ)) (y : Fin (n-1) → Bool) (v : ℕ) : Bool :=
  BCirc.evW (⟨gl, 0⟩ : BCirc (n-1)) y v

theorem newEv_eq_nev (s : RSt) {n : ℕ} (y : Fin (n-1) → Bool) (v : ℕ) : newEv s y v = nev s.newg y v := rfl
theorem newEv_rep_irrel (s : RSt) {n : ℕ} (y : Fin (n-1) → Bool) (v : ℕ) (r : List (Option ℕ)) :
    newEv (s := { s with rep := r }) y v = newEv s y v := rfl

structure Inv {n : ℕ} (C : BCirc n) (i : Fin n) (y : Fin (n-1) → Bool) (k : ℕ)
    (s : RSt) : Prop where
  len : s.rep.length = n + k
  live : ∀ (w v : ℕ), s.rep.getD w none = some v → BCirc.evW C (ins i y) w = newEv s y v
  valid : ∀ (w v : ℕ), s.rep.getD w none = some v → v < n - 1 + s.newg.length
  dead : ∀ (w : ℕ), s.rep.getD w none = none → w < s.rep.length → BCirc.evW C (ins i y) w = false

theorem get_append_last {α} (l : List α) (x : α) (h : l.length < (l ++ [x]).length) :
    (l ++ [x])[l.length]'h = x := List.getElem_concat_length rfl h

theorem wf_append {n : ℕ} (s : RSt) (hwf : (⟨s.newg,0⟩ : BCirc (n-1)).WF)
    (op : GateOp) (p q : ℕ) (hp : p < n-1 + s.newg.length) (hq : q < n-1 + s.newg.length) :
    (⟨s.newg ++ [(op,p,q)], 0⟩ : BCirc (n-1)).WF := by
  refine ⟨?_, by simp⟩
  intro g hg
  have hglen : (s.newg ++ [(op,p,q)]).length = s.newg.length + 1 := by simp
  rw [hglen] at hg
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hg) with hlt | heq
  · have h := hwf.1 g hlt
    rw [List.get_eq_getElem] at h ⊢
    rw [List.getElem_append_left hlt]; exact h
  · subst heq
    simp only [List.get_eq_getElem]; rw [get_append_last]; exact ⟨hp, hq⟩

theorem newEv_step_old {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) (y : Fin (n-1) → Bool) {v : ℕ}
    (hv : v < n - 1 + s.newg.length) :
    newEv (s.step n g) y v = newEv s y v := by
  rcases hra : s.repAt g.2.1 with _ | p
  · rcases hrb : s.repAt g.2.2 with _ | q
    · rcases hgg : g.1 with _ | _ <;> (unfold newEv; rw [show (s.step n g).newg = s.newg from by unfold RSt.step; simp only [hgg, hra, hrb]])
    · rcases hgg : g.1 with _ | _
      · unfold newEv; rw [show (s.step n g).newg = s.newg from by unfold RSt.step; simp only [hgg, hra, hrb]]
      · unfold newEv; rw [show (s.step n g).newg = s.newg from by unfold RSt.step; simp only [hgg, hra, hrb]]
  · rcases hrb : s.repAt g.2.2 with _ | q
    · rcases hgg : g.1 with _ | _
      · unfold newEv; rw [show (s.step n g).newg = s.newg from by unfold RSt.step; simp only [hgg, hra, hrb]]
      · unfold newEv; rw [show (s.step n g).newg = s.newg from by unfold RSt.step; simp only [hgg, hra, hrb]]
    · rcases hgg : g.1 with _ | _
      · unfold newEv
        rw [show (s.step n g).newg = s.newg ++ [(GateOp.and, p, q)] from by unfold RSt.step; simp only [hgg, hra, hrb]]
        rw [BCirc.evW_newg_append s.newg (GateOp.and, p, q) y v hv]
      · unfold newEv
        rw [show (s.step n g).newg = s.newg ++ [(GateOp.or, p, q)] from by unfold RSt.step; simp only [hgg, hra, hrb]]
        rw [BCirc.evW_newg_append s.newg (GateOp.or, p, q) y v hv]

theorem wf_append_list {n : ℕ} (gl : List (GateOp × ℕ × ℕ)) (hwf : (⟨gl,0⟩ : BCirc (n-1)).WF)
    (op : GateOp) (p q : ℕ) (hp : p < n-1 + gl.length) (hq : q < n-1 + gl.length) :
    (⟨gl ++ [(op,p,q)], 0⟩ : BCirc (n-1)).WF :=
  wf_append ⟨gl, []⟩ hwf op p q hp hq

theorem nev_append {n : ℕ} (gl : List (GateOp × ℕ × ℕ)) (y : Fin (n-1) → Bool)
    (hwf : (⟨gl,0⟩ : BCirc (n-1)).WF) (op : GateOp) (p q : ℕ)
    (hp : p < n-1 + gl.length) (hq : q < n-1 + gl.length) :
    nev (gl ++ [(op,p,q)]) y ((n-1) + gl.length)
      = gapp op (BCirc.evW (⟨gl,0⟩ : BCirc (n-1)) y p) (BCirc.evW (⟨gl,0⟩ : BCirc (n-1)) y q) := by
  unfold nev
  have hg : gl.length < (gl ++ [(op,p,q)]).length := by simp
  rw [BCirc.evW_gate _ (wf_append_list gl hwf op p q hp hq) _ gl.length hg]
  simp only [List.get_eq_getElem, get_append_last]
  rw [BCirc.evW_append_prefix (⟨gl,0⟩ : BCirc (n-1)) y (op,p,q) p hp,
      BCirc.evW_append_prefix (⟨gl,0⟩ : BCirc (n-1)) y (op,p,q) q hq]

theorem newEv_append (s : RSt) {n : ℕ} (y : Fin (n-1) → Bool)
    (hwf : (⟨s.newg,0⟩ : BCirc (n-1)).WF) (op : GateOp) (p q : ℕ)
    (hp : p < n-1 + s.newg.length) (hq : q < n-1 + s.newg.length) :
    newEv (s := { s with newg := s.newg ++ [(op, p, q)] }) y ((n-1) + s.newg.length)
      = gapp op (BCirc.evW (⟨s.newg,0⟩ : BCirc (n-1)) y p)
                 (BCirc.evW (⟨s.newg,0⟩ : BCirc (n-1)) y q) := by
  unfold newEv
  have hg : s.newg.length < (s.newg ++ [(op, p, q)]).length := by simp
  rw [BCirc.evW_gate _ (wf_append s hwf op p q hp hq) _ s.newg.length hg]
  simp only [List.get_eq_getElem, get_append_last]
  rw [BCirc.evW_append_prefix (⟨s.newg,0⟩ : BCirc (n-1)) y (op,p,q) p hp,
      BCirc.evW_append_prefix (⟨s.newg,0⟩ : BCirc (n-1)) y (op,p,q) q hq]

theorem repAt_append_old (s : RSt) (o : Option ℕ) (w : ℕ) (hw : w < s.rep.length) :
    ({ s with rep := s.rep ++ [o] } : RSt).repAt w = s.repAt w := by
  simp only [RSt.repAt]; rw [List.getD_append _ _ _ _ hw]

theorem repAt_append_self_some (s : RSt) (v : ℕ) :
    ({ s with rep := s.rep ++ [some v] } : RSt).repAt s.rep.length = some v := by
  simp only [RSt.repAt]; rw [List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]; rfl
theorem repAt_append_self_none (s : RSt) :
    ({ s with rep := s.rep ++ [none] } : RSt).repAt s.rep.length = none := by
  simp only [RSt.repAt]; rw [List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]; rfl

theorem step_len {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) :
    (s.step n g).rep.length = s.rep.length + 1 := by
  unfold RSt.step; split <;> simp [List.length_append]

/-- `step`'s rep value, determined by the op and the two arg reps. -/
theorem step_rep_and_pp {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) (p q : ℕ)
    (hop : g.1 = .and) (ha : s.repAt g.2.1 = some p) (hb : s.repAt g.2.2 = some q) :
    (s.step n g).rep = s.rep ++ [some ((n-1) + s.newg.length)] := by
  conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem step_rep_or_pp {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) (p q : ℕ)
    (hop : g.1 = .or) (ha : s.repAt g.2.1 = some p) (hb : s.repAt g.2.2 = some q) :
    (s.step n g).rep = s.rep ++ [some ((n-1) + s.newg.length)] := by
  conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem step_rep_or_pn {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) (p : ℕ)
    (hop : g.1 = .or) (ha : s.repAt g.2.1 = some p) (hb : s.repAt g.2.2 = none) :
    (s.step n g).rep = s.rep ++ [some p] := by
  conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem step_rep_or_np {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) (q : ℕ)
    (hop : g.1 = .or) (ha : s.repAt g.2.1 = none) (hb : s.repAt g.2.2 = some q) :
    (s.step n g).rep = s.rep ++ [some q] := by
  conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem step_rep_nn {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ)
    (hop : ¬ g.1 = .or ∨ True) (ha : s.repAt g.2.1 = none) (hb : s.repAt g.2.2 = none) :
    (s.step n g).rep = s.rep ++ [none] := by
  conv_lhs => rw [RSt.step]
  cases h : g.1 <;> simp_all [hop]
theorem step_rep_and_pn {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) (p : ℕ)
    (hop : g.1 = .and) (ha : s.repAt g.2.1 = some p) (hb : s.repAt g.2.2 = none) :
    (s.step n g).rep = s.rep ++ [none] := by
  conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem step_rep_and_np {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) (q : ℕ)
    (hop : g.1 = .and) (ha : s.repAt g.2.1 = none) (hb : s.repAt g.2.2 = some q) :
    (s.step n g).rep = s.rep ++ [none] := by
  conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem step_newg_or_np {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) (q : ℕ)
    (hop : g.1 = .or) (ha : s.repAt g.2.1 = none) (hb : s.repAt g.2.2 = some q) :
    (s.step n g).newg = s.newg := by conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem step_newg_or_pn {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) (p : ℕ)
    (hop : g.1 = .or) (ha : s.repAt g.2.1 = some p) (hb : s.repAt g.2.2 = none) :
    (s.step n g).newg = s.newg := by conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem newEv_newg_eq (s s' : RSt) {n : ℕ} (y : Fin (n-1) → Bool) (v : ℕ) (h : s'.newg = s.newg) :
    newEv s' y v = newEv s y v := by
  unfold newEv; rw [h]
theorem step_full_and_pp {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) (p q : ℕ)
    (hop : g.1 = .and) (ha : s.repAt g.2.1 = some p) (hb : s.repAt g.2.2 = some q) :
    s.step n g = { newg := s.newg ++ [(.and, p, q)], rep := s.rep ++ [some ((n-1) + s.newg.length)] } := by
  conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem step_full_or_pp {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) (p q : ℕ)
    (hop : g.1 = .or) (ha : s.repAt g.2.1 = some p) (hb : s.repAt g.2.2 = some q) :
    s.step n g = { newg := s.newg ++ [(.or, p, q)], rep := s.rep ++ [some ((n-1) + s.newg.length)] } := by
  conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem step_rep_and_nn {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ)
    (hop : g.1 = .and) (ha : s.repAt g.2.1 = none) (hb : s.repAt g.2.2 = none) :
    (s.step n g).rep = s.rep ++ [none] := by
  conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem step_rep_or_others {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ)
    (hop : g.1 = .or) (ha : s.repAt g.2.1 = none) (hb : s.repAt g.2.2 = none) :
    (s.step n g).rep = s.rep ++ [none] := by
  conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]

/-- New-circuit `newg` after an AND/OR-kept step. -/
theorem step_newg_and {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) (p q : ℕ)
    (hop : g.1 = .and) (ha : s.repAt g.2.1 = some p) (hb : s.repAt g.2.2 = some q) :
    (s.step n g).newg = s.newg ++ [(.and, p, q)] := by
  conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem step_newg_or {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) (p q : ℕ)
    (hop : g.1 = .or) (ha : s.repAt g.2.1 = some p) (hb : s.repAt g.2.2 = some q) :
    (s.step n g).newg = s.newg ++ [(.or, p, q)] := by
  conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem step_newg_and_pn {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) (p : ℕ)
    (hop : g.1 = .and) (ha : s.repAt g.2.1 = some p) (hb : s.repAt g.2.2 = none) :
    (s.step n g).newg = s.newg := by conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem step_newg_and_np {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) (q : ℕ)
    (hop : g.1 = .and) (ha : s.repAt g.2.1 = none) (hb : s.repAt g.2.2 = some q) :
    (s.step n g).newg = s.newg := by conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem step_newg_and_nn {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ)
    (hop : g.1 = .and) (ha : s.repAt g.2.1 = none) (hb : s.repAt g.2.2 = none) :
    (s.step n g).newg = s.newg := by conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]
theorem step_newg_or_others {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ)
    (hop : g.1 = .or) (ha : s.repAt g.2.1 = none) (hb : s.repAt g.2.2 = none) :
    (s.step n g).newg = s.newg := by conv_lhs => rw [RSt.step]; simp only [hop, ha, hb]

/-- Case kept (AND/OR, both live) at the NEW wire: w = s.rep.length. -/
theorem step_live_aux_kept {n : ℕ} (C : BCirc n) (i : Fin n) (y : Fin (n-1) → Bool)
    (k : ℕ) (s : RSt) (hlen : s.rep.length = n + k)
    (g : GateOp × ℕ × ℕ) (p q : ℕ) (op : GateOp) (hop : g.1 = op)
    (hra : s.repAt g.2.1 = some p) (hrb : s.repAt g.2.2 = some q)
    (hp : p < n-1 + s.newg.length) (hq : q < n-1 + s.newg.length)
    (hlive : ∀ (w v : ℕ), s.rep.getD w none = some v → BCirc.evW C (ins i y) w = newEv s y v)
    (hgateval : BCirc.evW C (ins i y) (n + k) = gapp g.1 (BCirc.evW C (ins i y) g.2.1) (BCirc.evW C (ins i y) g.2.2))
    (hargval : ∀ (a : ℕ), a = g.2.1 ∨ a = g.2.2 → BCirc.evW C (ins i y) a =
      (match s.repAt a with | some v => newEv s y v | none => false))
    (hwf : (⟨s.newg, 0⟩ : BCirc (n-1)).WF) :
    BCirc.evW C (ins i y) (s.rep.length) = newEv (s.step n g) y ((n-1) + s.newg.length) := by
  rw [hlen, hgateval, hop, hargval g.2.1 (Or.inl rfl), hargval g.2.2 (Or.inr rfl), hra, hrb]
  rw [newEv_eq_nev (s.step n g) y ((n-1) + s.newg.length)]
  cases op with
  | and => rw [step_newg_and s g p q hop hra hrb, nev_append s.newg y hwf .and p q hp hq]; rfl
  | or => rw [step_newg_or s g p q hop hra hrb, nev_append s.newg y hwf .or p q hp hq]; rfl


theorem step_live_aux_collapse_a {n : ℕ} (C : BCirc n) (i : Fin n) (y : Fin (n-1) → Bool)
    (k : ℕ) (s : RSt) (hlen : s.rep.length = n + k)
    (g : GateOp × ℕ × ℕ) (p : ℕ)
    (hlive : ∀ (w v : ℕ), s.rep.getD w none = some v → BCirc.evW C (ins i y) w = newEv s y v)
    (hgateval : BCirc.evW C (ins i y) (n + k) = gapp g.1 (BCirc.evW C (ins i y) g.2.1) (BCirc.evW C (ins i y) g.2.2))
    (hargval : ∀ (a : ℕ), a = g.2.1 ∨ a = g.2.2 → BCirc.evW C (ins i y) a =
      (match s.repAt a with | some v => newEv s y v | none => false))
    (hop : g.1 = .or) (hra : s.repAt g.2.1 = some p) (hrb : s.repAt g.2.2 = none) :
    BCirc.evW C (ins i y) (s.rep.length) = newEv (s := { s with rep := s.rep ++ [some p] }) y p := by
  rw [hlen, hgateval, hop, hargval g.2.1 (Or.inl rfl), hargval g.2.2 (Or.inr rfl)]
  rw [hra, hrb]
  simp only [gapp_or, Bool.or_false, newEv_rep_irrel]
/-- Collapse (OR none-p): new wire value = p's newEv. -/
theorem step_live_aux_collapse_b {n : ℕ} (C : BCirc n) (i : Fin n) (y : Fin (n-1) → Bool)
    (k : ℕ) (s : RSt) (hlen : s.rep.length = n + k)
    (g : GateOp × ℕ × ℕ) (p : ℕ)
    (hlive : ∀ (w v : ℕ), s.rep.getD w none = some v → BCirc.evW C (ins i y) w = newEv s y v)
    (hgateval : BCirc.evW C (ins i y) (n + k) = gapp g.1 (BCirc.evW C (ins i y) g.2.1) (BCirc.evW C (ins i y) g.2.2))
    (hargval : ∀ (a : ℕ), a = g.2.1 ∨ a = g.2.2 → BCirc.evW C (ins i y) a =
      (match s.repAt a with | some v => newEv s y v | none => false))
    (hop : g.1 = .or) (hra : s.repAt g.2.1 = none) (hrb : s.repAt g.2.2 = some p) :
    BCirc.evW C (ins i y) (s.rep.length) = newEv (s := { s with rep := s.rep ++ [some p] }) y p := by
  rw [hlen, hgateval, hop, hargval g.2.1 (Or.inl rfl), hargval g.2.2 (Or.inr rfl)]
  rw [hra, hrb]
  simp only [gapp_or, Bool.false_or, newEv_rep_irrel]

theorem getD_some_lt {l : List (Option ℕ)} {w v : ℕ} (h : l.getD w none = some v) : w < l.length := by
  by_contra hlt
  rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at h
  exact absurd h (by simp)

/-- **Step preservation of the invariant.** -/
theorem step_inv {n : ℕ} (C : BCirc n) (hC : C.WF) (i : Fin n) (y : Fin (n-1) → Bool)
    (k : ℕ) (s : RSt) (hInv : Inv C i y k s)
    (g : GateOp × ℕ × ℕ) (hgk : k < C.gates.length) (hgeq : C.gates.get ⟨k, hgk⟩ = g)
    (hwf : (⟨s.newg, 0⟩ : BCirc (n-1)).WF) :
    Inv C i y (k+1) (s.step n g) := by
  obtain ⟨hlen, hlive, hvalid, hdead⟩ := hInv
  have hb1 : g.2.1 < n + k := by rw [← hgeq]; exact (hC.1 k hgk).1
  have hb2 : g.2.2 < n + k := by rw [← hgeq]; exact (hC.1 k hgk).2
  have hgateval : BCirc.evW C (ins i y) (n + k) = gapp g.1 (BCirc.evW C (ins i y) g.2.1) (BCirc.evW C (ins i y) g.2.2) := by
    have := BCirc.evW_gate C hC (ins i y) k hgk
    rw [hgeq] at this; exact this
  have hargval : ∀ (a : ℕ), a = g.2.1 ∨ a = g.2.2 → BCirc.evW C (ins i y) a =
      (match s.repAt a with | some v => newEv s y v | none => false) := by
    intro a ha
    cases hra : s.repAt a with
    | some v => simp only; exact hlive a v (by rw [RSt.repAt] at hra; exact hra)
    | none => simp only; exact hdead a (by rw [RSt.repAt] at hra; exact hra) (by omega)
  have hnewWF : ∀ (op : GateOp) (p q : ℕ), p < n-1 + s.newg.length → q < n-1 + s.newg.length →
      (⟨s.newg ++ [(op,p,q)], 0⟩ : BCirc (n-1)).WF := fun op p q hp hq => wf_append s hwf op p q hp hq
  refine ⟨by rw [step_len, hlen]; ring, ?_, ?_, ?_⟩
  · -- live
    intro w v hv
    by_cases hw : w = s.rep.length
    · subst hw
      rcases hra : s.repAt g.2.1 with _ | p
      · rcases hrb : s.repAt g.2.2 with _ | q
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_nn s g hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            exact absurd hv (by simp)
          · rw [step_rep_or_others s g hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            exact absurd hv (by simp)
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_np s g q hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            exact absurd hv (by simp)
          · rw [step_rep_or_np s g q hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            obtain rfl := Option.some.inj hv
            exact (newEv_newg_eq (s.step n g) { s with rep := s.rep ++ [some q] } y q (step_newg_or_np s g q hgg hra hrb).symm).symm ▸ step_live_aux_collapse_b C i y k s hlen g q hlive hgateval hargval hgg hra hrb
      · rcases hrb : s.repAt g.2.2 with _ | q
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_pn s g p hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            exact absurd hv (by simp)
          · rw [step_rep_or_pn s g p hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            obtain rfl := Option.some.inj hv
            exact (newEv_newg_eq (s.step n g) { s with rep := s.rep ++ [some p] } y p (step_newg_or_pn s g p hgg hra hrb).symm).symm ▸ step_live_aux_collapse_a C i y k s hlen g p hlive hgateval hargval hgg hra hrb
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_pp s g p q hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            obtain rfl := Option.some.inj hv
            exact step_live_aux_kept C i y k s hlen g p q .and hgg hra hrb (hvalid _ _ hra) (hvalid _ _ hrb) hlive hgateval hargval hwf
          · rw [step_rep_or_pp s g p q hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            obtain rfl := Option.some.inj hv
            exact step_live_aux_kept C i y k s hlen g p q .or hgg hra hrb (hvalid _ _ hra) (hvalid _ _ hrb) hlive hgateval hargval hwf
    · -- old wire: w < s.rep.length
      have hwle : w ≤ s.rep.length := by
        have h1 := getD_some_lt hv; rw [step_len] at h1; omega
      have hwlt : w < s.rep.length := by omega
      have key : ∀ (r : List (Option ℕ)), (s.rep ++ r).getD w none = s.rep.getD w none :=
        fun r => by rw [List.getD_append _ _ _ _ hwlt]
      rcases hra : s.repAt g.2.1 with _ | p
      · rcases hrb : s.repAt g.2.2 with _ | q
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_nn s g hgg hra hrb] at hv; rw [key] at hv
            rw [newEv_step_old s g y (hvalid w v hv)]; exact hlive w v hv
          · rw [step_rep_or_others s g hgg hra hrb] at hv; rw [key] at hv
            rw [newEv_step_old s g y (hvalid w v hv)]; exact hlive w v hv
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_np s g q hgg hra hrb] at hv; rw [key] at hv
            rw [newEv_step_old s g y (hvalid w v hv)]; exact hlive w v hv
          · rw [step_rep_or_np s g q hgg hra hrb] at hv; rw [key] at hv
            rw [newEv_step_old s g y (hvalid w v hv)]; exact hlive w v hv
      · rcases hrb : s.repAt g.2.2 with _ | q
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_pn s g p hgg hra hrb] at hv; rw [key] at hv
            rw [newEv_step_old s g y (hvalid w v hv)]; exact hlive w v hv
          · rw [step_rep_or_pn s g p hgg hra hrb] at hv; rw [key] at hv
            rw [newEv_step_old s g y (hvalid w v hv)]; exact hlive w v hv
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_pp s g p q hgg hra hrb] at hv; rw [key] at hv
            rw [newEv_step_old s g y (hvalid w v hv)]; exact hlive w v hv
          · rw [step_rep_or_pp s g p q hgg hra hrb] at hv; rw [key] at hv
            rw [newEv_step_old s g y (hvalid w v hv)]; exact hlive w v hv
  · -- valid: reps of live wires are valid new wires
    intro w v hv
    have hvlt := getD_some_lt hv
    rw [step_len] at hvlt
    by_cases hw : w = s.rep.length
    · subst hw
      rcases hra : s.repAt g.2.1 with _ | p
      · rcases hrb : s.repAt g.2.2 with _ | q
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_nn s g hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            exact absurd hv (by simp)
          · rw [step_rep_or_others s g hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            exact absurd hv (by simp)
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_np s g q hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            exact absurd hv (by simp)
          · rw [step_rep_or_np s g q hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            obtain rfl := Option.some.inj hv
            rw [step_newg_or_np s g q hgg hra hrb]; exact hvalid g.2.2 q hrb
      · rcases hrb : s.repAt g.2.2 with _ | q
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_pn s g p hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            exact absurd hv (by simp)
          · rw [step_rep_or_pn s g p hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            obtain rfl := Option.some.inj hv
            rw [step_newg_or_pn s g p hgg hra hrb]; exact hvalid g.2.1 p hra
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_pp s g p q hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            obtain rfl := Option.some.inj hv
            rw [step_newg_and s g p q hgg hra hrb]; simp
          · rw [step_rep_or_pp s g p q hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv
            obtain rfl := Option.some.inj hv
            rw [step_newg_or s g p q hgg hra hrb]; simp
    · have hwlt2 : w < s.rep.length := by omega
      have key : ∀ (r : List (Option ℕ)), (s.rep ++ r).getD w none = s.rep.getD w none :=
        fun r => by rw [List.getD_append _ _ _ _ hwlt2]
      rcases hra : s.repAt g.2.1 with _ | p
      · rcases hrb : s.repAt g.2.2 with _ | q
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_nn s g hgg hra hrb] at hv; rw [key] at hv
            have hh := hvalid w v hv; rw [step_newg_and_nn s g hgg hra hrb]; exact hh
          · rw [step_rep_or_others s g hgg hra hrb] at hv; rw [key] at hv
            have hh := hvalid w v hv; rw [step_newg_or_others s g hgg hra hrb]; exact hh
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_np s g q hgg hra hrb] at hv; rw [key] at hv
            have hh := hvalid w v hv; rw [step_newg_and_np s g q hgg hra hrb]; exact hh
          · rw [step_rep_or_np s g q hgg hra hrb] at hv; rw [key] at hv
            have hh := hvalid w v hv; rw [step_newg_or_np s g q hgg hra hrb]; exact hh
      · rcases hrb : s.repAt g.2.2 with _ | q
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_pn s g p hgg hra hrb] at hv; rw [key] at hv
            have hh := hvalid w v hv; rw [step_newg_and_pn s g p hgg hra hrb]; exact hh
          · rw [step_rep_or_pn s g p hgg hra hrb] at hv; rw [key] at hv
            have hh := hvalid w v hv; rw [step_newg_or_pn s g p hgg hra hrb]; exact hh
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_pp s g p q hgg hra hrb] at hv; rw [key] at hv
            have hh := hvalid w v hv
            rw [step_newg_and s g p q hgg hra hrb]; simp only [List.length_append, List.length_singleton]; omega
          · rw [step_rep_or_pp s g p q hgg hra hrb] at hv; rw [key] at hv
            have hh := hvalid w v hv
            rw [step_newg_or s g p q hgg hra hrb]; simp only [List.length_append, List.length_singleton]; omega
  · -- dead
    intro w hv hwlt
    by_cases hw : w = s.rep.length
    · -- new wire, dead rep
      subst hw
      have hv' : (s.step n g).rep.getD s.rep.length none = none := hv
      rw [hlen, hgateval, hargval g.2.1 (Or.inl rfl), hargval g.2.2 (Or.inr rfl)]
      rcases hra : s.repAt g.2.1 with _ | p
      · rcases hrb : s.repAt g.2.2 with _ | q
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_nn s g hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv'
            simp [gapp_and]
          · rw [step_rep_or_others s g hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv'
            simp [gapp_or]
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_np s g q hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv'
            simp [gapp_and]
          · rw [step_rep_or_np s g q hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv'
            exact absurd hv' (by simp)
      · rcases hrb : s.repAt g.2.2 with _ | q
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_pn s g p hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv'
            simp [gapp_and]
          · rw [step_rep_or_pn s g p hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv'
            exact absurd hv' (by simp)
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_pp s g p q hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv'
            exact absurd hv' (by simp)
          · rw [step_rep_or_pp s g p q hgg hra hrb, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self] at hv'
            exact absurd hv' (by simp)
    · have hwlt2 : w < s.rep.length := by rw [step_len] at hwlt; omega
      have key : ∀ (r : List (Option ℕ)), (s.rep ++ r).getD w none = s.rep.getD w none :=
        fun r => by rw [List.getD_append _ _ _ _ hwlt2]
      rcases hra : s.repAt g.2.1 with _ | p
      · rcases hrb : s.repAt g.2.2 with _ | q
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_nn s g hgg hra hrb] at hv; rw [key] at hv; exact hdead w hv hwlt2
          · rw [step_rep_or_others s g hgg hra hrb] at hv; rw [key] at hv; exact hdead w hv hwlt2
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_np s g q hgg hra hrb] at hv; rw [key] at hv; exact hdead w hv hwlt2
          · rw [step_rep_or_np s g q hgg hra hrb] at hv; rw [key] at hv; exact hdead w hv hwlt2
      · rcases hrb : s.repAt g.2.2 with _ | q
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_pn s g p hgg hra hrb] at hv; rw [key] at hv; exact hdead w hv hwlt2
          · rw [step_rep_or_pn s g p hgg hra hrb] at hv; rw [key] at hv; exact hdead w hv hwlt2
        · rcases hgg : g.1 with _ | _
          · rw [step_rep_and_pp s g p q hgg hra hrb] at hv; rw [key] at hv; exact hdead w hv hwlt2
          · rw [step_rep_or_pp s g p q hgg hra hrb] at hv; rw [key] at hv; exact hdead w hv hwlt2


theorem evW_input (C : BCirc n) {x : Fin n → Bool} {j : ℕ} (hj : j < n) :
    BCirc.evW C x j = x ⟨j, hj⟩ := by
  unfold BCirc.evW BCirc.valList
  rw [BCirc.foldl_step_getD_prefix (L := C.gates) (BCirc.inputs x) j (by simpa [BCirc.inputs_length] using hj)]
  exact BCirc.inputs_getD' hj

inductive InCone {n : ℕ} (C : BCirc n) : ℕ → ℕ → Prop where
  | input (i : ℕ) : InCone C i i
  | arg1 {i g} (hg : g < C.gates.length)
      (h : InCone C i (C.gates.get ⟨g, hg⟩).2.1) : InCone C i (n + g)
  | arg2 {i g} (hg : g < C.gates.length)
      (h : InCone C i (C.gates.get ⟨g, hg⟩).2.2) : InCone C i (n + g)

theorem evW_congr_cone {n : ℕ} (C : BCirc n) (hC : C.WF) :
    ∀ (w : ℕ), w < n + C.gates.length →
      ∀ {x x' : Fin n → Bool},
      (∀ (j : Fin n), InCone C j.1 w → x j = x' j) →
      BCirc.evW C x w = BCirc.evW C x' w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw x x' hagree
    by_cases hwi : w < n
    · rw [RSt.evW_input C hwi, RSt.evW_input C hwi]
      exact hagree ⟨w, hwi⟩ (InCone.input w)
    · have hwi' : n ≤ w := Nat.le_of_not_lt hwi
      set g := w - n with hgdef
      have hgn : w = n + g := by omega
      have hg : g < C.gates.length := by omega
      rw [hgn, BCirc.evW_gate C hC x g hg, BCirc.evW_gate C hC x' g hg]
      congr 1
      · have hb1w : (C.gates.get ⟨g, hg⟩).2.1 < w := by
          have := (hC.1 g hg).1; omega
        have hb1len : (C.gates.get ⟨g, hg⟩).2.1 < n + C.gates.length := by
          have := (hC.1 g hg).1; omega
        exact ih (C.gates.get ⟨g, hg⟩).2.1 hb1w hb1len (fun j hjc => hagree j (by rw [hgn]; exact InCone.arg1 hg hjc))
      · have hb2w : (C.gates.get ⟨g, hg⟩).2.2 < w := by
          have := (hC.1 g hg).2; omega
        have hb2len : (C.gates.get ⟨g, hg⟩).2.2 < n + C.gates.length := by
          have := (hC.1 g hg).2; omega
        exact ih (C.gates.get ⟨g, hg⟩).2.2 hb2w hb2len (fun j hjc => hagree j (by rw [hgn]; exact InCone.arg2 hg hjc))

theorem newEv_init_val (y : Fin (n-1) → Bool) (v : ℕ) (hv : v < n - 1) :
    newEv (RSt.init n i) y v = y ⟨v, hv⟩ := by
  unfold newEv RSt.init BCirc.evW BCirc.valList
  rw [show (List.foldl BCirc.step (BCirc.inputs y) ([] : List (GateOp × ℕ × ℕ))) = BCirc.inputs y from rfl]
  exact BCirc.inputs_getD' hv

theorem Inv_init (C : BCirc n) (i : Fin n) (y : Fin (n-1) → Bool) :
    Inv C i y 0 (RSt.init n i) := by
  refine ⟨by rw [RSt.init_rep_len]; omega, ?_, ?_, ?_⟩
  · intro w v hv
    by_cases hw : w < n
    · by_cases hwi : w = i.1
      · rw [RSt.init_rep_dead hw hwi] at hv; exact absurd hv (by simp)
      · rw [RSt.init_rep_live hw hwi] at hv
        obtain rfl := Option.some.inj hv
        rw [evW_input C hw, newEv_init_val y _ (projIdx_lt i hw hwi)]
        unfold ins
        rw [dif_neg hwi]
    · rw [RSt.init, List.getD_eq_default _ _ (by simp; omega)] at hv; exact absurd hv (by simp)
  · intro w v hv
    by_cases hw : w < n
    · by_cases hwi : w = i.1
      · rw [RSt.init_rep_dead hw hwi] at hv; exact absurd hv (by simp)
      · rw [RSt.init_rep_live hw hwi] at hv
        obtain rfl := Option.some.inj hv
        exact projIdx_lt i hw hwi
    · rw [RSt.init, List.getD_eq_default _ _ (by simp; omega)] at hv; exact absurd hv (by simp)
  · intro w hv hwlt
    have hw : w < n := by rw [RSt.init_rep_len] at hwlt; exact hwlt
    -- hv : rep.getD w = none, w<n; init rep is none iff w = i.1
    have hwi : w = i.1 := by
      by_contra hne
      rw [RSt.init_rep_live hw hne] at hv; exact absurd hv (by simp)
    rw [evW_input C hw]; unfold ins; rw [dif_pos hwi]


/-- The built circuit's `WF` is preserved by `step` (kept → `wf_append`; else unchanged). -/
theorem step_wf {n : ℕ} {C : BCirc n} {i : Fin n} {y : Fin (n-1) → Bool} {k : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ)
    (hwf : (⟨s.newg, 0⟩ : BCirc (n-1)).WF)
    (hv : Inv C i y k s) :
    (⟨(s.step n g).newg, 0⟩ : BCirc (n-1)).WF := by
  obtain ⟨hlen, hlive, hvalid, hdead⟩ := hv
  rcases hra : s.repAt g.2.1 with _ | p
  · rcases hrb : s.repAt g.2.2 with _ | q
    · rcases hgg : g.1 with _ | _
      · rw [step_newg_and_nn s g hgg hra hrb]; exact hwf
      · rw [step_newg_or_others s g hgg hra hrb]; exact hwf
    · rcases hgg : g.1 with _ | _
      · rw [step_newg_and_np s g q hgg hra hrb]; exact hwf
      · rw [step_newg_or_np s g q hgg hra hrb]; exact hwf
  · rcases hrb : s.repAt g.2.2 with _ | q
    · rcases hgg : g.1 with _ | _
      · rw [step_newg_and_pn s g p hgg hra hrb]; exact hwf
      · rw [step_newg_or_pn s g p hgg hra hrb]; exact hwf
    · rcases hgg : g.1 with _ | _
      · rw [step_newg_and s g p q hgg hra hrb]
        exact wf_append s hwf .and p q (hvalid g.2.1 p hra) (hvalid g.2.2 q hrb)
      · rw [step_newg_or s g p q hgg hra hrb]
        exact wf_append s hwf .or p q (hvalid g.2.1 p hra) (hvalid g.2.2 q hrb)


/-- The state after folding `step` over the first `m` gates. -/
def runSt (C : BCirc n) (i : Fin n) (m : ℕ) : RSt :=
  (C.gates.take m).foldl (RSt.step n) (RSt.init n i)

/-- Folding preserves the invariant and the built circuit's `WF` at every prefix `m ≤ length`. -/
theorem runSt_inv (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) (i : Fin n) (y : Fin (n-1) → Bool) :
    ∀ (m : ℕ) (hm : m ≤ C.gates.length),
      Inv C i y m (runSt C i m) ∧ (⟨(runSt C i m).newg, 0⟩ : BCirc (n-1)).WF := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · rw [runSt, List.take_zero, List.foldl_nil]; exact Inv_init C i y
    · rw [runSt, List.take_zero, List.foldl_nil]
      refine ⟨?_, ?_⟩
      · intro g hg; simp [RSt.init] at hg
      · simp only [RSt.init, List.length_nil]; omega
  | succ m ih =>
    intro hm
    have hm' : m < C.gates.length := by omega
    have hmle : m ≤ C.gates.length := by omega
    obtain ⟨hinv, hwf⟩ := ih hmle
    have hrun : runSt C i (m+1) = (runSt C i m).step n (C.gates.get ⟨m, hm'⟩) := by
      unfold runSt
      rw [List.take_succ_eq_append_getElem hm']
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [List.get_eq_getElem]
    rw [hrun]
    refine ⟨?_, ?_⟩
    · exact step_inv C hC i y m (runSt C i m) hinv (C.gates.get ⟨m, hm'⟩) hm' rfl hwf
    · exact step_wf (C := C) (i := i) (y := y) (k := m) (runSt C i m) (C.gates.get ⟨m, hm'⟩) hwf hinv


theorem pj_roundtrip (i : Fin n) {k : ℕ} (hk : k < n) (hne : k ≠ i.1) :
    (if projIdx i k < i.1 then projIdx i k else projIdx i k + 1) = k := by
  unfold projIdx
  by_cases h1 : k < i.1
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1]
    have hk' : ¬ (k - 1 < i.1) := by omega
    rw [if_neg hk']; omega
theorem pj_inj (i : Fin n) {k1 k2 : ℕ} (h1 : k1 < n) (h2 : k2 < n) (hn1 : k1 ≠ i.1) (hn2 : k2 ≠ i.1)
    (h : projIdx i k1 = projIdx i k2) : k1 = k2 := by
  have e1 := pj_roundtrip i h1 hn1; have e2 := pj_roundtrip i h2 hn2
  rw [h] at e1; rw [← e1, e2]

theorem weight_ins {n : ℕ} (i : Fin n) (y : Fin (n-1) → Bool) :
    weight (ins i y) = weight y := by
  unfold weight
  have key : ∀ k : Fin n, ins i y k = true → k ≠ i := by
    intro k hk h; rw [h, ins_self] at hk; exact absurd hk (by simp)
  -- the two true-sets are equinumerous via projIdx
  set A := Finset.univ.filter (fun k : Fin n => ins i y k = true)
  set B := Finset.univ.filter (fun k : Fin (n-1) => y k = true)
  have hmemA : ∀ k : Fin n, k ∈ A ↔ ins i y k = true := by intro k; simp [A]
  have hmemB : ∀ k : Fin (n-1), k ∈ B ↔ y k = true := by intro k; simp [B]
  have hfA : ∀ (k : Fin n) (hk : k ∈ A), (⟨projIdx i k.1, projIdx_lt i k.2 (fun h => key k ((hmemA k).mp hk) (Fin.ext h))⟩ : Fin (n-1)) ∈ B := by
    intro k hk
    rw [hmemB]; rw [hmemA] at hk
    rw [ins] at hk
    by_cases h : k.1 = i.1
    · rw [dif_pos h] at hk; exact absurd hk (by simp)
    · rw [dif_neg h] at hk
      convert hk using 1 <;> (unfold projIdx; split <;> omega)
  refine Finset.card_bij (fun k hk => ⟨projIdx i k.1, projIdx_lt i k.2 (fun h => key k ((hmemA k).mp hk) (Fin.ext h))⟩) hfA ?_ ?_
  · intro k1 hk1 k2 hk2 heq
    simp only [Fin.mk.injEq] at heq
    exact Fin.ext (pj_inj i k1.2 k2.2 (fun h => key k1 ((hmemA k1).mp hk1) (Fin.ext h)) (fun h => key k2 ((hmemA k2).mp hk2) (Fin.ext h)) heq)
  · intro b hb
    rw [hmemB] at hb
    refine ⟨⟨if b.1 < i.1 then b.1 else b.1 + 1, by have := b.2; have := i.2; split <;> omega⟩, ?_, ?_⟩
    · rw [hmemA, ins]
      by_cases h : (if b.1 < i.1 then b.1 else b.1 + 1) = i.1
      · exfalso; split_ifs at h <;> omega
      · rw [dif_neg h]
        have hv : projIdx i (if b.1 < i.1 then b.1 else b.1 + 1) = b.1 := by unfold projIdx; split_ifs <;> omega
        show y ⟨projIdx i (if b.1 < i.1 then b.1 else b.1 + 1), _⟩ = true
        rw [show (⟨projIdx i (if b.1 < i.1 then b.1 else b.1+1), _⟩ : Fin (n-1)) = b from Fin.ext hv]
        exact hb
    · simp only [Fin.mk.injEq]; unfold projIdx; split_ifs with h1 h2 h3 <;> first | rfl | omega

theorem threshold_ins {n : ℕ} (i : Fin n) (y : Fin (n-1) → Bool) (k : ℕ) :
    threshold n k (ins i y) = threshold (n-1) k y := by
  unfold threshold; rw [weight_ins]


/-- The invariant at `m = length` applied to the output: if the output rep is `some v`, then the
new wire `v` computes `evW C (ins i y) out`. -/
theorem runSt_out {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) (i : Fin n) (y : Fin (n-1) → Bool) :
    Inv C i y C.gates.length (runSt C i C.gates.length) :=
  (runSt_inv C hC hn i y C.gates.length (Nat.le_refl _)).1

/-- **Correctness of the restriction:** if the output wire of `C` is live (rep `= some v`), the
restricted circuit `⟨(runSt C i len).newg, v⟩` computes the same Boolean function as
`y ↦ evW C (ins i y) out`. -/
theorem runSt_computes {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) (i : Fin n) (y : Fin (n-1) → Bool)
    {v : ℕ} (hv : (runSt C i C.gates.length).rep.getD C.out none = some v) :
    BCirc.beval (⟨(runSt C i C.gates.length).newg, v⟩ : BCirc (n-1)) y
      = BCirc.evW C (ins i y) C.out := by
  have hinv := runSt_out C hC hn i y
  have hlive := hinv.live C.out v hv
  -- beval of new circuit at out v = newEv (runSt) y v = evW C (ins i y) out
  unfold BCirc.beval BCirc.evW
  rw [show (BCirc.valList (⟨(runSt C i C.gates.length).newg, v⟩ : BCirc (n-1)) y) =
      BCirc.valList (⟨(runSt C i C.gates.length).newg, 0⟩ : BCirc (n-1)) y from rfl]
  exact hlive.symm

def orCount (l : List (GateOp × ℕ × ℕ)) : ℕ := (l.filter (fun g => g.1 = GateOp.or)).length
theorem orCount_cons (g : GateOp × ℕ × ℕ) (t : List (GateOp × ℕ × ℕ)) :
    orCount (g :: t) = orCount t + (if g.1 = GateOp.or then 1 else 0) := by
  unfold orCount
  by_cases h : g.1 = GateOp.or
  · simp only [h, if_true, List.filter_cons, decide_true, List.length_cons]
  · simp only [h, if_false, List.filter_cons, decide_false, Bool.false_eq_true]; omega

def stepOr (s : RSt) (g : GateOp × ℕ × ℕ) : ℕ :=
  match g.1, RSt.repAt s g.2.1, RSt.repAt s g.2.2 with
  | GateOp.or, some _, some _ => 1
  | _, _, _ => 0

theorem stepOr_le (s : RSt) (g : GateOp × ℕ × ℕ) :
    stepOr s g ≤ (if g.1 = GateOp.or then 1 else 0) := by
  unfold stepOr; split <;> simp_all
theorem orCount_step {n : ℕ} (s : RSt) (g : GateOp × ℕ × ℕ) :
    orCount (RSt.step n s g).newg = orCount s.newg + stepOr s g := by
  unfold RSt.step stepOr orCount
  split <;> simp_all [List.filter_append]

def stepBoth (n : ℕ) (p : RSt × ℕ) (g : GateOp × ℕ × ℕ) : RSt × ℕ :=
  (RSt.step n p.1 g, p.2 + stepOr p.1 g)

theorem runBoth_spec {n : ℕ} :
    ∀ (l : List (GateOp × ℕ × ℕ)) (s : RSt) (acc : ℕ),
      (l.foldl (stepBoth n) (s, acc)).1 = l.foldl (RSt.step n) s ∧
      orCount (l.foldl (RSt.step n) s).newg + acc = orCount s.newg + (l.foldl (stepBoth n) (s, acc)).2 := by
  intro l
  induction l with
  | nil => intro s acc; exact ⟨rfl, by simp [orCount]⟩
  | cons g t ih =>
    intro s acc
    obtain ⟨h1, h2⟩ := ih (RSt.step n s g) (acc + stepOr s g)
    refine ⟨by simp only [List.foldl_cons, stepBoth]; exact h1, ?_⟩
    simp only [List.foldl_cons, stepBoth] at h1 h2 ⊢
    have hos := orCount_step (n := n) s g
    simp only [orCount] at hos h2 ⊢
    omega

/-- The number of OR-gates dropped by the restriction at input `i`. -/
theorem orCount_foldl_le {n : ℕ} :
    ∀ (l : List (GateOp × ℕ × ℕ)) (s : RSt),
      orCount (l.foldl (RSt.step n) s).newg ≤ orCount s.newg + orCount l := by
  intro l
  induction l with
  | nil => intro s; simp [orCount]
  | cons g t ih =>
    intro s
    simp only [List.foldl_cons]
    have h1 := ih (RSt.step n s g)
    have h2 := orCount_step (n := n) s g
    have h3 := stepOr_le s g
    rw [orCount_cons]
    by_cases hg : g.1 = GateOp.or
    · simp only [hg, if_true] at h3 ⊢; omega
    · simp only [hg, if_false] at h3 ⊢; omega

def Kval {n : ℕ} (C : BCirc n) (i : Fin n) : ℕ := orCount C.gates - orCount (runSt C i C.gates.length).newg

theorem orCount_top {n : ℕ} (C : BCirc n) (i : Fin n) :
    orCount (runSt C i C.gates.length).newg = orCount C.gates - Kval C i := by
  unfold Kval
  have h := (runBoth_spec (n := n) (C.gates.take C.gates.length) (RSt.init n i) 0).2
  rw [List.take_length] at h
  simp only [RSt.init, orCount, List.filter_nil, List.length_nil, Nat.zero_add] at h
  -- h : orCount(newg) + 0 = 0 + Ksum ; want orCount = orCount C - (orCount C - orCount newg)
  have hle : orCount (runSt C i C.gates.length).newg ≤ orCount C.gates := by
    have hr := orCount_foldl_le (n := n) C.gates (RSt.init n i)
    rw [show (runSt C i C.gates.length).newg = (C.gates.foldl (RSt.step n) (RSt.init n i)).newg from by
      unfold runSt; rw [List.take_length]]
    have : orCount (RSt.init n i).newg = 0 := rfl
    omega
  have hx : orCount (runSt C i C.gates.length).newg ≤ orCount C.gates := hle
  show orCount (runSt C i C.gates.length).newg = orCount C.gates - (orCount C.gates - orCount (runSt C i C.gates.length).newg)
  omega



def uPy (n : ℕ) (i : Fin n) : Fin (n-1) → Bool := fun _ => true
def uPt' {n : ℕ} (i : Fin n) : Fin n → Bool := fun t => decide (t ≠ i)
theorem ins_uPy {n : ℕ} (i : Fin n) : ins i (uPy n i) = uPt' i := by
  funext k; rw [show ins i (uPy n i) k = (if k = i then false else true) from by
    unfold ins uPy
    by_cases h : k.1 = i.1
    · rw [dif_pos h]; simp [show k = i from Fin.ext h]
    · rw [dif_neg h]; simp [show k ≠ i from fun hh => h (congrArg Fin.val hh)]]
  unfold uPt'; by_cases h : k = i <;> simp [h]
theorem uPt'_weight {n : ℕ} (i : Fin n) : weight (uPt' i) = n - 1 := by
  unfold weight uPt'
  rw [show (Finset.univ.filter (fun k => decide (k ≠ i) = true)) = Finset.univ.erase i from ?_]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  · ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · intro hk; exact ⟨fun h => by simp [h] at hk, trivial⟩
    · intro hk; simp [hk.1]

theorem out_rep_some {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n) (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    (i : Fin n) :
    ∃ v, (runSt C i C.gates.length).rep.getD C.out none = some v := by
  by_contra h
  have hnone : (runSt C i C.gates.length).rep.getD C.out none = none := by
    cases hh : (runSt C i C.gates.length).rep.getD C.out none with
    | none => rfl
    | some v => exact absurd ⟨v, hh⟩ h
  have hinv := (runSt_inv C hC (by omega) i (uPy n i) C.gates.length (Nat.le_refl _)).1
  have hdead := hinv.dead C.out hnone (by rw [hinv.len]; exact hC.2)
  unfold BCirc.beval at hdead
  have : BCirc.evW C (ins i (uPy n i)) C.out = threshold n 2 (ins i (uPy n i)) := by
    rw [← hcomp (ins i (uPy n i))]; rfl
  rw [ins_uPy] at this
  unfold threshold at this
  rw [uPt'_weight] at this
  rw [show decide (2 ≤ n - 1) = true from by simp; omega] at this
  rw [ins_uPy] at hdead; rw [this] at hdead; exact absurd hdead (by simp)


-- D := the restricted circuit ⟨runSt.newg, v⟩ computes T_{n-1}^2
-- Given out_rep_some gives v with rep out = some v, runSt_computes gives beval D y = evW C (ins i y) out
-- = threshold n 2 (ins i y) = threshold (n-1) 2 y.
theorem restrict_computes_T {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) (i : Fin n) :
    ∃ (D : BCirc (n-1)), D.WF ∧ (∀ y, BCirc.beval D y = threshold (n-1) 2 y) ∧
      orCount D.gates = orCount C.gates - Kval C i := by
  obtain ⟨v, hv⟩ := out_rep_some C hC hn hcomp i
  refine ⟨⟨(runSt C i C.gates.length).newg, v⟩, ?_, ?_, ?_⟩
  · -- WF of D
    obtain ⟨hinv, hwf⟩ := runSt_inv C hC (by omega) i (uPy n i) C.gates.length (Nat.le_refl _)
    refine ⟨hwf.1, ?_⟩
    exact hinv.valid C.out v hv
  · intro y
    rw [runSt_computes C hC (by omega) i y hv]
    rw [show BCirc.evW C (ins i y) C.out = BCirc.beval C (ins i y) from rfl, hcomp (ins i y), threshold_ins]
  · -- orCount D.gates = orCount C - Kval
    rw [orCount_top]


theorem Kval_le {n : ℕ} (C : BCirc n) (i : Fin n) : Kval C i ≤ orCount C.gates := by
  unfold Kval; exact Nat.sub_le _ _

theorem yao_bound_assuming
    (comb : ∀ {m : ℕ} (C : BCirc m), C.WF → (∀ z, BCirc.beval C z = threshold m 2 z) → 3 ≤ m →
      ∃ i : Fin m, 2 ≤ Kval C i)
    : ∀ (n : ℕ), 2 ≤ n → ∀ (C : BCirc n), C.WF → (∀ z, BCirc.beval C z = threshold n 2 z) →
      2 * n - 4 ≤ orCount C.gates := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn C hC hcomp
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · interval_cases n <;> simp
    · obtain ⟨i, hi⟩ := comb C hC hcomp hge
      obtain ⟨D, hDwf, hDcomp, hDor⟩ := restrict_computes_T C hC hge hcomp i
      have ihD := ih (n-1) (by omega) (by omega) D hDwf hDcomp
      rw [hDor] at ihD
      have hle := Kval_le C i
      omega


/-- Top point: coordinate `i` is `false`, all others `true`. -/
def uPt {n : ℕ} (i : Fin n) : Fin n → Bool := fun t => decide (t ≠ i)
/-- All-true vector over `n-1` coordinates. -/
def yAll {m : ℕ} : Fin m → Bool := fun _ => true

theorem ins_yAll {n : ℕ} (i : Fin n) : ins i (yAll (m := n-1)) = uPt i := by
  funext k; unfold ins uPt yAll
  by_cases h : k.1 = i.1
  · rw [dif_pos h]; simp [show k = i from Fin.ext h]
  · rw [dif_neg h]; simp [show k ≠ i from fun hh => h (congrArg Fin.val hh)]

theorem uPt_self {n : ℕ} (i : Fin n) : uPt i i = false := by simp [uPt]

theorem newEv_yAll_true {n : ℕ} (s : RSt) {v : ℕ}
    (hwf : (⟨s.newg, 0⟩ : BCirc (n-1)).WF)
    (hv : v < n - 1 + s.newg.length) :
    newEv (n := n) s yAll v = true := by
  unfold newEv; exact BCirc.evW_all_true ⟨s.newg,0⟩ hwf (by simpa using hv)

/-- **Key bridge:** at the top point, a wire is `none` (dead) in the restriction fold
iff its value at `uPt i` is `false`. -/
theorem rep_none_iff_dead {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) (i : Fin n)
    (m : ℕ) (hm : m ≤ C.gates.length) {w : ℕ} (hw : w < n + m) :
    ((runSt C i m).rep.getD w none = none ↔ BCirc.evW C (uPt i) w = false) := by
  obtain ⟨hinv, hwf⟩ := runSt_inv C hC hn i yAll m hm
  have hlen : (runSt C i m).rep.length = n + m := hinv.len
  have hwrep : w < (runSt C i m).rep.length := by rw [hlen]; exact hw
  constructor
  · intro hnone; have := hinv.dead w hnone hwrep; rw [ins_yAll] at this; exact this
  · intro hdead
    by_contra hne
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hne
    have hlive := hinv.live w v hv; rw [ins_yAll] at hlive; rw [hlive] at hdead
    have hval := newEv_yAll_true (n := n) (runSt C i m) hwf (hinv.valid w v hv)
    rw [hval] at hdead; exact Bool.noConfusion hdead

/-- "good OR" at `i`: OR gate whose two arguments are both `true` at `u_i`. -/
def isGoodOr (C : BCirc n) (i : Fin n) (g : GateOp × ℕ × ℕ) : Bool :=
  decide (g.1 = GateOp.or) && BCirc.evW C (uPt i) g.2.1 && BCirc.evW C (uPt i) g.2.2

/-- Per-gate step increment `stepOr` equals `1` exactly on good-OR gates. -/
theorem stepOr_good {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) (i : Fin n)
    {k : ℕ} (hk : k < C.gates.length) :
    stepOr (runSt C i k) (C.gates.get ⟨k, hk⟩)
      = (if isGoodOr C i (C.gates.get ⟨k, hk⟩) = true then 1 else 0) := by
  have hb1 : (C.gates.get ⟨k, hk⟩).2.1 < n + k := (hC.1 k hk).1
  have hb2 : (C.gates.get ⟨k, hk⟩).2.2 < n + k := (hC.1 k hk).2
  have e1 := rep_none_iff_dead C hC hn i k (Nat.le_of_lt hk) hb1
  have e2 := rep_none_iff_dead C hC hn i k (Nat.le_of_lt hk) hb2
  unfold stepOr isGoodOr
  simp only [RSt.repAt]
  rcases hra : (runSt C i k).rep.getD (C.gates.get ⟨k,hk⟩).2.1 none with _ | p
  · have h1f : BCirc.evW C (uPt i) (C.gates.get ⟨k,hk⟩).2.1 = false := e1.mp hra
    rw [List.get_eq_getElem] at h1f
    rcases hrb : (runSt C i k).rep.getD (C.gates.get ⟨k,hk⟩).2.2 none with _ | q
    · rcases hgg : (C.gates.get ⟨k,hk⟩).1 with _ | _ <;> (rw [List.get_eq_getElem] at hgg; simp [hgg, h1f, hra, hrb])
    · rcases hgg : (C.gates.get ⟨k,hk⟩).1 with _ | _ <;> (rw [List.get_eq_getElem] at hgg; simp [hgg, h1f, hra, hrb])
  · rcases hrb : (runSt C i k).rep.getD (C.gates.get ⟨k,hk⟩).2.2 none with _ | q
    · have h2f : BCirc.evW C (uPt i) (C.gates.get ⟨k,hk⟩).2.2 = false := e2.mp hrb
      rw [List.get_eq_getElem] at h2f
      rcases hgg : (C.gates.get ⟨k,hk⟩).1 with _ | _ <;> (rw [List.get_eq_getElem] at hgg; simp [hgg, h2f, hra, hrb])
    · have h1t : BCirc.evW C (uPt i) (C.gates.get ⟨k,hk⟩).2.1 = true := by
        cases hv1 : BCirc.evW C (uPt i) (C.gates.get ⟨k,hk⟩).2.1 with
        | false => exact absurd (e1.mpr hv1) (by rw [hra]; simp)
        | true => rfl
      have h2t : BCirc.evW C (uPt i) (C.gates.get ⟨k,hk⟩).2.2 = true := by
        cases hv2 : BCirc.evW C (uPt i) (C.gates.get ⟨k,hk⟩).2.2 with
        | false => exact absurd (e2.mpr hv2) (by rw [hrb]; simp)
        | true => rfl
      rw [List.get_eq_getElem] at h1t h2t
      rcases hgg : (C.gates.get ⟨k,hk⟩).1 with _ | _ <;> (rw [List.get_eq_getElem] at hgg; simp [hgg, h1t, h2t, hra, hrb])

theorem foldl_count {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (a : ℕ),
      l.foldl (fun acc g => acc + (if p g then 1 else 0)) a = a + (l.filter p).length := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons g t ih =>
    intro a
    rw [List.foldl_cons, ih (a + (if p g then 1 else 0)), List.filter_cons]
    by_cases h : p g = true
    · rw [if_pos h, if_pos h]; simp only [List.length_cons]; omega
    · rw [if_neg h, if_neg h]; simp

/-- At every prefix `m`, the OR-count of the built circuit is the number of good-OR gates
(= OR gates whose two arguments are both true at the top point `u_i`) among the first `m` gates. -/
theorem orCount_eq_good {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) (i : Fin n) :
    ∀ (m : ℕ) (hm : m ≤ C.gates.length),
      orCount (runSt C i m).newg = ((C.gates.take m).filter (isGoodOr C i)).length := by
  intro m
  induction m with
  | zero => intro _; simp only [runSt, List.take_zero, List.foldl_nil, List.filter_nil, List.length_nil]; rfl
  | succ m ih =>
    intro hm
    have hm' : m < C.gates.length := by omega
    have hmle : m ≤ C.gates.length := by omega
    have hrun : runSt C i (m+1) = (runSt C i m).step n (C.gates.get ⟨m, hm'⟩) := by
      unfold runSt; rw [List.take_succ_eq_append_getElem hm']
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.get_eq_getElem]
    rw [hrun, orCount_step, ih hmle]
    rw [List.take_succ_eq_append_getElem hm', List.filter_append, List.length_append]
    rw [stepOr_good C hC hn i hm']
    -- goal: filter(take m).length + (if isGoodOr(get m) then 1 else 0) = filter(take m).length + filter([get m]).length
    congr 1
    rw [List.filter_singleton]
    rw [List.get_eq_getElem]
    by_cases h : isGoodOr C i (C.gates[m]'hm') = true
    · rw [if_pos h]; simp [h]
    · rw [if_neg h]; simp [h]

/-- **Counting identity:** `Kval C i = #OR(C) − #{good-OR gates at u_i}`. -/
theorem Kval_eq {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) (i : Fin n) :
    Kval C i = orCount C.gates - (C.gates.filter (isGoodOr C i)).length := by
  unfold Kval
  rw [orCount_eq_good C hC hn i C.gates.length (Nat.le_refl _), List.take_length]

def isBadOr {n : ℕ} (C : BCirc n) (i : Fin n) (g : GateOp × ℕ × ℕ) : Bool :=
  decide (g.1 = GateOp.or) && (BCirc.evW C (uPt i) g.2.1 == false || BCirc.evW C (uPt i) g.2.2 == false)
def isOrG (g : GateOp × ℕ × ℕ) : Bool := decide (g.1 = GateOp.or)
theorem isOr_split {n : ℕ} (C : BCirc n) (i : Fin n) (g : GateOp × ℕ × ℕ) :
    (if isOrG g then 1 else 0) = (if isGoodOr C i g then 1 else 0) + (if isBadOr C i g then 1 else 0) := by
  unfold isOrG isGoodOr isBadOr
  rcases hg : g.1 with _ | _ <;> simp [hg]
  rcases ha : BCirc.evW C (uPt i) g.2.1 with _ | _ <;>
    rcases hb : BCirc.evW C (uPt i) g.2.2 with _ | _ <;> simp [ha, hb]

theorem filter_len_split {α : Type*} (l : List α) (a b c : α → Bool)
    (h : ∀ x, (if a x then 1 else 0) = (if b x then 1 else 0) + (if c x then 1 else 0)) :
    (l.filter a).length = (l.filter b).length + (l.filter c).length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    have hx := h x
    cases hax : a x <;> cases hbx : b x <;> cases hcx : c x <;>
      simp only [hax, hbx, hcx, Bool.false_eq_true, if_true, if_false, List.length_cons] at hx ⊢ <;>
      omega

theorem orCount_eq_filter_orG (l : List (GateOp × ℕ × ℕ)) : orCount l = (l.filter isOrG).length := rfl

theorem Kval_eq_bad {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) (i : Fin n) :
    Kval C i = (C.gates.filter (isBadOr C i)).length := by
  rw [Kval_eq C hC hn i, orCount_eq_filter_orG]
  have hsplit := filter_len_split C.gates isOrG (isGoodOr C i) (isBadOr C i) (fun g => isOr_split C i g)
  -- hsplit : #isOrG = #good + #bad ; so #isOr - #good = #bad. Need #good <= #isOr.
  omega

def DeadAt {n : ℕ} (C : BCirc n) (i : Fin n) (w : ℕ) : Prop := BCirc.evW C (uPt i) w = false

/-- If `C` computes `T_n^2` with `n ≥ 3`, the output is `true` at the top point `uPt i`. -/
theorem out_live {n : ℕ} (C : BCirc n) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) (i : Fin n) :
    BCirc.evW C (uPt i) C.out = true := by
  have h := hcomp (uPt i)
  rw [show BCirc.evW C (uPt i) C.out = BCirc.beval C (uPt i) from rfl, h]
  unfold threshold
  rw [decide_eq_true_eq]
  -- weight (uPt i) = n - 1 >= 2
  unfold weight uPt
  rw [show (Finset.univ.filter (fun k => decide (k ≠ i) = true)).card = n - 1 from by
    rw [show (Finset.univ.filter (fun k => decide (k ≠ i) = true)) = Finset.univ.erase i from by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · intro hk; exact ⟨fun hc => by simp [hc] at hk, trivial⟩
      · intro hk; simp [hk.1]]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]]
  omega


theorem out_indep_of_not_cone {n : ℕ} (C : BCirc n) (hC : C.WF) (i : Fin n)
    (hnot : ¬ InCone C i.1 C.out) (x : Fin n → Bool) :
    BCirc.evW C x C.out = BCirc.evW C (fun k => if k = i then !x i else x k) C.out := by
  apply evW_congr_cone C hC C.out hC.2
  intro j hjc
  have hji : j ≠ i := by rintro rfl; exact hnot hjc
  simp [hji]

theorem weight_pair {n : ℕ} (i j : Fin n) (hji : j ≠ i) :
    weight (fun k : Fin n => decide (k = i ∨ k = j)) = 2 := by
  unfold weight
  rw [show (Finset.univ.filter (fun k => decide (k = i ∨ k = j) = true)) = ({i, j} : Finset (Fin n)) from by
    ext k; simp [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]]
  rw [Finset.card_pair (Ne.symm hji)]

theorem weight_single {n : ℕ} (j : Fin n) : weight (fun k : Fin n => decide (k = j)) = 1 := by
  unfold weight
  rw [show (Finset.univ.filter (fun k => decide (k = j) = true)) = ({j} : Finset (Fin n)) from by
    ext k; simp [Finset.mem_filter]]
  simp

theorem exists_depends {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∃ x : Fin n → Bool, threshold n 2 x ≠ threshold n 2 (fun k => if k = i then !x i else x k) := by
  obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    exact exists_ne i
  refine ⟨fun k => decide (k = i ∨ k = j), ?_⟩
  have hflip : (fun k => if k = i then !(fun k => decide (k = i ∨ k = j)) i else (fun k => decide (k = i ∨ k = j)) k)
      = fun k => decide (k = j) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [Ne.symm hji]
    · by_cases hk2 : k = j
      · subst hk2; simp [hk, hji]
      · simp [hk, hk2]
  rw [hflip]
  -- Now: threshold n 2 ({i,j}) ≠ threshold n 2 ({j})
  have h1 := weight_pair i j hji
  have h2 := weight_single j
  unfold threshold
  rw [h1, h2]
  simp

theorem inCone_out_of_computes {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) (i : Fin n) :
    InCone C i.1 C.out := by
  by_contra hnot
  obtain ⟨x, hx⟩ := exists_depends (by omega : 2 ≤ n) i
  have eindep := out_indep_of_not_cone C hC i hnot x
  simp only [BCirc.beval] at hcomp
  have e1 : BCirc.evW C x C.out = threshold n 2 x := hcomp x
  have e2 : BCirc.evW C (fun k => if k = i then !x i else x k) C.out
      = threshold n 2 (fun k => if k = i then !x i else x k) := hcomp _
  rw [e1, e2] at eindep
  exact hx eindep


theorem gapp_and_eq_false (a b : Bool) : gapp .and a b = false ↔ (a = false ∨ b = false) := by
  cases a <;> cases b <;> simp [gapp]
theorem gate_dead_arg_isBad {n : ℕ} (C : BCirc n) (hC : C.WF) (i : Fin n) {g : ℕ}
    (hg : g < C.gates.length) (hlive : ¬ DeadAt C i (n+g))
    (hdeadarg : DeadAt C i (C.gates.get ⟨g, hg⟩).2.1 ∨ DeadAt C i (C.gates.get ⟨g, hg⟩).2.2) :
    isBadOr C i (C.gates.get ⟨g, hg⟩) = true := by
  have hval := BCirc.evW_gate C hC (uPt i) g hg
  rcases hgg : (C.gates.get ⟨g, hg⟩).1 with _ | _
  · exfalso; apply hlive; unfold DeadAt
    rw [hval, hgg, gapp_and_eq_false]; exact hdeadarg
  · unfold isBadOr; rw [hgg]; simp only [decide_true, Bool.true_and]
    unfold DeadAt at hdeadarg; rcases hdeadarg with h | h <;> rw [h] <;> simp

theorem exists_bad_or {n : ℕ} (C : BCirc n) (hC : C.WF) (i : Fin n) {w : ℕ}
    (hwd : DeadAt C i w) :
    ∀ {v : ℕ}, InCone C w v → ¬ DeadAt C i v →
      ∃ g : Fin C.gates.length, isBadOr C i (C.gates.get g) = true := by
  intro v hc
  induction hc with
  | input => intro hv; exact absurd hwd hv
  | @arg1 g hg h ih =>
    intro hv
    by_cases hdead : DeadAt C i (C.gates.get ⟨g, hg⟩).2.1
    · exact ⟨⟨g, hg⟩, gate_dead_arg_isBad C hC i hg hv (Or.inl hdead)⟩
    · exact ih hdead
  | @arg2 g hg h ih =>
    intro hv
    by_cases hdead : DeadAt C i (C.gates.get ⟨g, hg⟩).2.2
    · exact ⟨⟨g, hg⟩, gate_dead_arg_isBad C hC i hg hv (Or.inr hdead)⟩
    · exact ih hdead

theorem filter_nonempty_of_exists {α} (l : List α) (p : α → Bool)
    (h : ∃ x ∈ l, p x = true) : 0 < (l.filter p).length := by
  obtain ⟨x, hx, hp⟩ := h
  have : x ∈ l.filter p := by rw [List.mem_filter]; exact ⟨hx, hp⟩
  exact List.length_pos_of_mem this

theorem Kval_pos {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) (i : Fin n)
    (hcone : InCone C i.1 C.out) (hlive : ¬ DeadAt C i C.out) :
    1 ≤ Kval C i := by
  have hdead_i : DeadAt C i i.1 := by
    unfold DeadAt uPt
    rw [RSt.evW_input C i.2]; simp
  obtain ⟨g, hg⟩ := exists_bad_or C hC i hdead_i hcone hlive
  have hex : ∃ x ∈ C.gates, isBadOr C i x = true := ⟨C.gates.get g, List.get_mem _ _, hg⟩
  rw [Kval_eq_bad C hC hn i]
  exact filter_nonempty_of_exists _ _ hex


/-- For a circuit computing `T_n^2` (`n ≥ 3`), `Kval C i ≥ 1` for EVERY input `i`. -/
theorem Kval_pos_all {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) (i : Fin n) :
    1 ≤ Kval C i := by
  have hcone := inCone_out_of_computes C hC hn hcomp i
  have hlive : ¬ DeadAt C i C.out := by
    unfold DeadAt
    rw [out_live C hn hcomp i]; simp
  exact Kval_pos C hC (by omega) i hcone hlive

noncomputable def Dset {n : ℕ} (C : BCirc n) (w : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => BCirc.evW C (uPt i) w = false)
theorem mem_Dset {n : ℕ} (C : BCirc n) (w : ℕ) (i : Fin n) :
    i ∈ Dset C w ↔ BCirc.evW C (uPt i) w = false := by unfold Dset; simp
theorem isBadOr_eq {n : ℕ} (C : BCirc n) (i : Fin n) (g : GateOp × ℕ × ℕ) :
    isBadOr C i g = (decide (g.1 = GateOp.or) && (decide (i ∈ Dset C g.2.1) || decide (i ∈ Dset C g.2.2))) := by
  unfold isBadOr; simp only [mem_Dset]
  by_cases h1 : g.1 = GateOp.or <;>
    by_cases e1 : BCirc.evW C (uPt i) g.2.1 = false <;>
      by_cases e2 : BCirc.evW C (uPt i) g.2.2 = false <;> simp [h1, e1, e2]
theorem Kval_eq_count2 {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) (i : Fin n) :
    Kval C i = (C.gates.filter (fun g => decide (g.1 = GateOp.or) && (decide (i ∈ Dset C g.2.1) || decide (i ∈ Dset C g.2.2)))).length := by
  rw [Kval_eq_bad C hC hn i]; congr 1
  exact List.filter_congr (fun g _ => isBadOr_eq C i g)
theorem sum_filter_indicator {α} (l : List α) (p : α → Bool) (q : α → Prop) [DecidablePred q]
    (h : ∀ x, p x = true ↔ q x) :
    (l.filter p).length = (l.map (fun x => if q x then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hp : p x = true
    · have hq : q x := (h x).mp hp
      rw [if_pos hp, if_pos hq]; simp only [List.length_cons]; omega
    · have hq : ¬ q x := fun hq => hp ((h x).mpr hq)
      rw [if_neg hp, if_neg hq]; simp only [Nat.zero_add]; exact ih
theorem Kval_eq_sumOR {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) (i : Fin n) :
    Kval C i = ((C.gates.filter (fun g => g.1 = GateOp.or)).map
      (fun g => if i ∈ (Dset C g.2.1 ∪ Dset C g.2.2) then 1 else 0)).sum := by
  rw [Kval_eq_count2 C hC hn i]
  rw [show (C.gates.filter (fun g => decide (g.1 = GateOp.or) && (decide (i ∈ Dset C g.2.1) || decide (i ∈ Dset C g.2.2))))
        = (C.gates.filter (fun g => g.1 = GateOp.or)).filter (fun g => i ∈ (Dset C g.2.1 ∪ Dset C g.2.2)) from by
    rw [List.filter_filter]; apply List.filter_congr; intro g _
    by_cases h1 : g.1 = GateOp.or <;> by_cases h2 : i ∈ Dset C g.2.1 <;>
      by_cases h3 : i ∈ Dset C g.2.2 <;> simp [h1, h2, h3, Finset.mem_union]]
  exact sum_filter_indicator _ _ _ (fun g => by
    by_cases h1 : i ∈ Dset C g.2.1 <;> by_cases h2 : i ∈ Dset C g.2.2 <;> simp [h1, h2, Finset.mem_union])
theorem sum_swap_indicator {n : ℕ} (l : List (GateOp × ℕ × ℕ)) (S : GateOp × ℕ × ℕ → Finset (Fin n)) :
    (Finset.univ.sum (fun i : Fin n => (l.map (fun g => if i ∈ S g then 1 else 0)).sum))
      = (l.map (fun g => (S g).card)).sum := by
  induction l with
  | nil => simp
  | cons g t ih =>
    simp_rw [List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, ih]
    congr 1
    rw [Finset.sum_boole (fun x => x ∈ S g) Finset.univ]
    rw [show (Finset.univ.filter (fun x => x ∈ S g)) = S g from by ext x; simp]
    exact Nat.cast_id _

/-- **Double count:** `Σ_i Kval C i = Σ_{OR g} |D(g.1) ∪ D(g.2)|`. -/
theorem sum_Kval_eq {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) :
    (Finset.univ.sum (fun i : Fin n => Kval C i))
      = ((C.gates.filter (fun g => g.1 = GateOp.or)).map (fun g => (Dset C g.2.1 ∪ Dset C g.2.2).card)).sum := by
  rw [show (Finset.univ.sum (fun i : Fin n => Kval C i)) =
      Finset.univ.sum (fun i : Fin n => ((C.gates.filter (fun g => g.1 = GateOp.or)).map
        (fun g => if i ∈ (Dset C g.2.1 ∪ Dset C g.2.2) then 1 else 0)).sum) from by
    apply Finset.sum_congr rfl; intro i _; rw [Kval_eq_sumOR C hC hn i]]
  exact sum_swap_indicator _ (fun g => Dset C g.2.1 ∪ Dset C g.2.2)

theorem sum_Kval_ge_n {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) :
    n ≤ Finset.univ.sum (fun i : Fin n => Kval C i) := by
  have : ∀ i : Fin n, 1 ≤ Kval C i := fun i => Kval_pos_all C hC hn hcomp i
  calc n = Finset.univ.sum (fun _ : Fin n => 1) := by simp
    _ ≤ Finset.univ.sum (fun i => Kval C i) := Finset.sum_le_sum (fun i _ => this i)


theorem exists_ge_two_of_sum {n : ℕ} (f : Fin n → ℕ)
    (hpos : ∀ i, 1 ≤ f i) (hsum : n + 1 ≤ Finset.univ.sum f) :
    ∃ i, 2 ≤ f i := by
  by_contra h
  push_neg at h
  -- all f i ≤ 1, with f i ≥ 1 => f i = 1 => sum = n
  have hall : ∀ i, f i = 1 := by
    intro i; have := h i; have := hpos i; omega
  have : Finset.univ.sum f = n := by
    rw [Finset.sum_congr rfl (fun i _ => hall i)]
    simp [Finset.card_univ, Fintype.card_fin]
  omega


theorem card_add_card_ge_union_add_one {α} [DecidableEq α] (A B : Finset α) (h : (A ∩ B).Nonempty) :
    (A ∪ B).card + 1 ≤ A.card + B.card := by
  have := Finset.card_union_add_card_inter A B
  have : 0 < (A ∩ B).card := Finset.card_pos.mpr h
  omega



theorem two_le_filter_length {α} [DecidableEq α] (l : List α) (p : α → Bool)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b)
    (hpa : p a = true) (hpb : p b = true) : 2 ≤ (l.filter p).length := by
  have ha' : a ∈ l.filter p := by rw [List.mem_filter]; exact ⟨ha, hpa⟩
  have hb' : b ∈ l.filter p := by rw [List.mem_filter]; exact ⟨hb, hpb⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha'
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hb'
  have hij : i.val ≠ j.val := by
    intro h
    apply hne
    have : i = j := Fin.ext h
    rw [← hi, ← hj, this]
  have := i.isLt; have := j.isLt; omega

theorem Kval_two_of_shared {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) (i : Fin n)
    {g1 g2 : GateOp × ℕ × ℕ} (hg1 : g1 ∈ C.gates) (hg2 : g2 ∈ C.gates)
    (hor1 : g1.1 = GateOp.or) (hor2 : g2.1 = GateOp.or) (hne : g1 ≠ g2)
    (h1 : i ∈ (Dset C g1.2.1 ∪ Dset C g1.2.2)) (h2 : i ∈ (Dset C g2.2.1 ∪ Dset C g2.2.2)) :
    2 ≤ Kval C i := by
  rw [Kval_eq_count2 C hC hn i]
  apply two_le_filter_length (C.gates) _ hg1 hg2 hne
  · rw [hor1]; simp only [decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    rw [Finset.mem_union] at h1; tauto
  · rw [hor2]; simp only [decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    rw [Finset.mem_union] at h2; tauto


/-- The D-set of the AND wire `x_i ∧ x_j` is `{i, j}`. -/
theorem Dset_and_inputs {n : ℕ} (C : BCirc n) (hC : C.WF) {k : ℕ} (hk : k < C.gates.length)
    (i j : Fin n) (hi : (C.gates.get ⟨k, hk⟩).1 = GateOp.and)
    (ha : (C.gates.get ⟨k, hk⟩).2.1 = i.1) (hb : (C.gates.get ⟨k, hk⟩).2.2 = j.1) :
    Dset C (n + k) = {i, j} := by
  ext m; rw [mem_Dset, Finset.mem_insert, Finset.mem_singleton]
  rw [BCirc.evW_gate C hC (uPt m) k hk, hi]
  have e1 : BCirc.evW C (uPt m) (C.gates.get ⟨k,hk⟩).2.1 = uPt m i := by rw [ha]; exact RSt.evW_input C i.2
  have e2 : BCirc.evW C (uPt m) (C.gates.get ⟨k,hk⟩).2.2 = uPt m j := by rw [hb]; exact RSt.evW_input C j.2
  rw [e1, e2, gapp_and_eq_false]
  unfold uPt
  simp only [decide_eq_false_iff_not, not_not]
  tauto


theorem Dset_input_eq_singleton {n : ℕ} (C : BCirc n) (i : Fin n) :
    Dset C i.1 = {i} := by
  ext j; rw [mem_Dset, Finset.mem_singleton]
  rw [RSt.evW_input C i.2]
  simp only [uPt, decide_eq_false_iff_not]
  constructor
  · intro h
    by_contra hne
    apply h
    intro hc
    exact hne (hc ▸ rfl)
  · intro h; subst h; simp

/-- If `a` is the AND wire of `x_p ∧ x_q` (p,q inputs) and OR `h` reads `a`, then `h`'s D-union
contains `p`. -/
theorem and_reader_covers {n : ℕ} (C : BCirc n) (hC : C.WF) {ka kh : ℕ}
    (hka : ka < C.gates.length) (hkh : kh < C.gates.length)
    (hor : (C.gates.get ⟨kh, hkh⟩).1 = GateOp.or)
    (hread : (C.gates.get ⟨kh, hkh⟩).2.1 = n + ka ∨ (C.gates.get ⟨kh, hkh⟩).2.2 = n + ka)
    (p q : Fin n) (hand : (C.gates.get ⟨ka, hka⟩).1 = GateOp.and)
    (hp : (C.gates.get ⟨ka, hka⟩).2.1 = p.1) (hq : (C.gates.get ⟨ka, hka⟩).2.2 = q.1) :
    p ∈ (Dset C (C.gates.get ⟨kh, hkh⟩).2.1 ∪ Dset C (C.gates.get ⟨kh, hkh⟩).2.2) := by
  have hd := Dset_and_inputs C hC hka p q hand hp hq
  rw [Finset.mem_union]
  rcases hread with h | h
  · left; rw [h]; rw [hd]; simp
  · right; rw [h]; rw [hd]; simp


end RSt
end Yao
end ThreshMon


/-!
# Structural facts for the Yao lower bound (`C∨(T_n^2) ≥ 2n − 4`)

`BCirc` stores gates in topological order, exactly like CSlib's `Program`/`Line`
(`Cslib.Computability.Circuit.Program`): the line for gate `g` may refer only to wires
`< n + g`.  Two consequences of this representation, which are the structural starting point of
Wegener's proof (pp. 154–155, “let `G` be the first gate; its predecessors are different variables
`x_i`, `x_j`”):

* `gate_zero_args_lt` — the very first gate reads only variables, its two arguments being `< n`;
* `gate_zero_args_are_inputs` — its arguments are genuine input variables (indexed by `Fin n`).

In an arbitrary DAG this is phrased as “the second node of a longest input–output chain is a gate
all of whose inputs are variables”; the topological numbering makes that immediate, so it is free
here.

## `D`-set propagation

The set `D(w) = {i : w is false at u_i}` (see `Yao.Dset`) satisfies, for the output of a gate,
`D(∧) = D(arg₁) ∪ D(arg₂)` and `D(∨) = D(arg₁) ∩ D(arg₂)` (`Dset_gate_and`, `Dset_gate_or`).
These are the bookkeeping identities of the elimination method; in particular they make the first
gate's contribution to `Kval` explicit.

## The ∧-case engines

Towards Wegener's remaining `I,J` analysis this file proves the
**both-dead frontier** `exists_or_covers_both` (a wire dead for two inputs `a,b` reaching a live
output yields an `∨`-gate dead for both — hence a bad-OR for each), its `∧`-gate instantiation
`least_useful_and_or_covers_both`, the successor extractor `succ_gate`, and the general
**cut-independence** engine `beval_indep_of_cut` (generalising `beval_indep_of_single`).  All are
axiom-clean.

Building on these, the **AND-cone / “first ∨-gate” engine** formalises the exact object Wegener
runs the `I,J` analysis on.  `AndReach C x w` (“`w` reachable from `x` along an `∧`-only path”),
`AndReach.dead` (all such wires are `false` at `u_a`), and `andReach_or_isBadOr` (any `∨`-gate
reading an `∧`-reachable wire of `a` is a bad-`∨` for `a` — Wegener's “the first `∨`-gates on the
paths from `x_i`”) build the counting core `Kval_two_of_andReach_pair`: two distinct `∨`-gates
reading `∧`-cone wires of `a` give `2 ≤ Kval C a`.  `not_andReach_out` (the output is never
`∧`-reachable, else `x_i = 0` would make `T_n^2 = 0`) and `exists_first_or`/`exists_first_or_input`
produce a first `∨`-gate, and `comb_of_andReach_pair` packages the final step of the `∧`-case,
reducing `comb` to the single combinatorial count `|Fa| ≥ 2 ∨ |Fb| ≥ 2` at the least-useful `∧`-gate.

Two further pieces support the gate-`0` instance of the `∧`-case (where the first gate is
guaranteed to read two input variables `a, b`, so its output wire `n + 0` is `∧`-reachable from
both): `AndReach.trans` (concatenation of `∧`-only paths, so a common `∧`-run can feed the same
`∨`-gate from either input) and `Kval_two_of_shared_and_wire` (two distinct `∨`-gates reading the
shared `∧`-gate wire `n + g0` are simultaneously bad-`∨` gates for the `∧`-gate's first input,
giving `2 ≤ Kval C a`).

## Case A engines and the ∧-case reduction (this session)

Two “Case A” engines turn *deadness of both arguments of a useful `∨`-gate `G`* into `2 ≤ Kval C a`:

* `caseA_two_of_andReach_both` — both arguments of `G` are `∧`-reachable from `a` (Wegener's
  “paths from `x_i` to both predecessors `I, J`”): then `n + G` is dead at `a`, and
  `kval_two_of_frontier_dead` yields a second bad-`∨` downstream;
* `caseA_two_of_dead_both` — the more general form where `a` is dead at both arguments
  (`a ∈ D(arg₁) ∩ D(arg₂)`) for *any* reason, not just `∧`-reachability.

`exists_or_covers_both_useful` and `least_useful_and_or_covers_both_useful` strengthen the both-dead
frontier lemma to also return the covering `∨`-gate's *usefulness*, exactly the hypothesis of
`kval_two_of_frontier_dead`.

With these, the `∧`-case at the least useful `∧`-gate on distinct inputs `a, b` is completely
reduced (verified exhaustively on thousands of small `T_n^2`-circuits, split four ways):

* if the frontier `∨`-gate `G` has `a` dead at *both* arguments → `caseA_two_of_dead_both`;
* if `G` has `b` dead at *both* arguments → `caseA_two_of_dead_both` (for `b`);
* if `G` has `a` dead at exactly one argument → `|Fa| ≥ 2`, closing via `comb_of_andReach_pair`;
* if `G` has `b` dead at exactly one argument → `|Fb| ≥ 2`, closing via `comb_of_andReach_pair`.

The only remaining formal gap is the linchpin of the last two bullets — *one argument of `G` dead for
`a` forces `a` to have a second first-`∨` gate* (equivalently `|Fa| ≥ 2`) — which is Wegener's
genuine minimality-based `res_J` step.  The equivalent sum form `Σᵢ Kval C i ≥ n + 1` (via
`exists_ge_two_of_sum`) is also verified universal and would close `comb` in one stroke.

The predicates `DeadBothUseful` (Case A) and `TwoFirstOr` (two first-`∨` gates) name these two
engine hypotheses, and `comb_of_and_dispatch` closes `comb` from the single four-way disjunction
`DeadBothUseful a ∨ DeadBothUseful b ∨ TwoFirstOr a ∨ TwoFirstOr b`.  Exhaustive testing on thousands
of small `T_n^2`-circuits confirms this disjunction always holds at the least useful `∧`-gate, so
`comb_of_and_dispatch` is now the exact interface: the one remaining task is to *derive* that
disjunction structurally (the `res_J` step for the `TwoFirstOr` branch).

### `comb` ↔ sum and the shared-`H` reduction

Three further axiom-clean ingredients sharpen the reduction:

* `comb_iff_sum` — for a `T_n^2`-circuit (`n ≥ 3`), `∃ i, 2 ≤ Kval C i` is *equivalent* to the strict
  sum bound `n + 1 ≤ Σ_i Kval C i`.  Together with the double count `sum_Kval_eq` this turns the crux
  into pure `D`-set counting, avoiding any per-gate case split.
* `no_dead_both_of_kval_one` — under `Kval C x = 1`, no *useful* `∨`-gate has `x` dead at both
  arguments: Wegener's Case A is impossible in the "only one bad-`∨`" regime.
* `exists_first_or_both` / `exists_first_or_both_useful` / `least_and_shared_badOr` — at the least
  useful `∧`-gate on distinct `a, b`, there is a *useful* `∨`-gate `H` reading a single wire
  `∧`-reachable from **both** inputs, hence simultaneously a bad-`∨` for `a` and `b`.  This is
  Wegener's gate `H ∈ Fa ∩ Fb`, the object his `I,J` analysis runs on, and it already lies on a path
  to the output.

### Final reduction to `Kval a = 1 ∧ Kval b = 1`

`comb_of_exists_kval_ne_one`, `comb_of_not_all_one`, and `comb_of_least_and_not_both_one` crystallise
the crux: since `Kval C i ≥ 1` for every input, `comb` holds as soon as *any* input has `Kval ≠ 1`,
so the entire remaining `∧`-case reduces to ruling out `Kval C a = 1 ∧ Kval C b = 1` at the
least-useful `∧`-gate (Wegener's `res_J` step).

### Direct bad-`∨` pairs

Two further axiom-clean engines express the count `2 ≤ Kval C a` through a concrete *pair of `∨`
gates* rather than through `Kval` bookkeeping:

* `Kval_two_of_direct_and_dead` — a `∨`-gate reading input `a` directly together with a distinct
  `∨`-gate reading any wire `u` that is dead at `a` (`a ∈ Dset C u`) are two bad-`∨` gates for `a`,
  giving `2 ≤ Kval C a`.  This generalises `Kval_two_of_shared_and_wire` away from the specific
  shared wire `n + g0`.
* `and_gate_orreader_shared_wire` — its `∧`-gate instance: for an `∧`-gate `g0` on distinct inputs
  `a, b` (whose output wire `n + g0` has `D`-set `{a, b}`), a direct `∨`-reader of `a` and a distinct
  `∨`-reader of `n + g0` give `2 ≤ Kval C a`; the general-position counterpart of
  `comb_and_gate0_two_orreaders`.

Two further proved sub-cases: `comb_least_and_two_orreaders` (two `∨`-readers of the least-useful
`∧`-gate's own wire `n + g` give `comb`, generalising the gate-`0` version), and
`Kval_two_of_two_direct_orreaders` (two `∨`-gates reading an input wire directly give `2 ≤ Kval`).

### Case B (Wegener's `res_J`) as a semantic engine

The final `∧`-case step is Wegener's Case B: at the least-useful `∧`-gate, if the unique first-`∨`
gate `H` (see `exists_first_or_both_useful`) has only *one* of its predecessors `∧`-reachable from
`a`, Wegener kills the `a`-side by `x_a = 0` after substituting the other predecessor `J`, and
concludes that `T_n^2` would become independent of `x_a` — a contradiction.  The reusable semantic
core of this argument is now fully formalised and axiom-clean:

* `AndReach.evW_false` / `andReach_gate_false` — along an `∧`-only path every wire is `false` at any
  assignment making the source `false` (generalising `AndReach.dead_of_dead` from `uPt a`);
* `beval_indep_of_cut2` — an output-restricted form of the cut-independence engine: the structural
  cut hypothesis is only required for gates that are both downstream of the cut wire `w0` *and*
  reach the output (all the induction uses), which is precisely what domination supplies;
* `hcut2_of_domination` — "every `a`-descendant wire that reaches the output is a descendant of `J`"
  implies the cut hypothesis;
* `caseB_semantic_contra2` — if `J` dominates all `a`-paths to the output and `b` `∧`-reaches `J`,
  then no `T_n^2`-circuit exists (the `x_a`-independence contradiction).  **Caveat:** the
  `hdom`-domination hypothesis is *unsatisfiable* for an essential `a` (it forces `InCone J a` with
  `J ≥ n`), so this engine is vacuous for its intended use.  The *sound* replacement is the
  separation engine `beval_indep_of_sep` + `hsep_of_caseB` + `caseB_contra_sep` in the
  “Step (3.3.2): the sound separation engine” section.

For the single-bad-`∨` regime, `kval_one_not_dead_both`, `kval_one_exactly_one_arg`, and
`kval_one_survives_frontier` pin down the precise structure when `Kval C a = 1`: `a` is dead at
*exactly one* argument of the frontier `∨`-gate and survives its output (so Case A is excluded and
only Case B remains).  The residual open fact is the genuine minimality/domination step that forces
`J` to dominate every `a`-path; empirically Case B (a single `∧`-reachable predecessor) never occurs
at the least-useful `∧`-gate of a `T_n^2`-circuit, so this branch is only reached in circuits that
already fail to compute `T_n^2`.

Two further axiom-clean bookkeeping lemmas sharpen the single-bad-`∨` regime:
`kval_one_no_second` (under `Kval C i = 1`, two distinct bad-`∨` gates for `i` cannot exist, by
`Kval_ge_two_of_two_pos`), and `kval_one_unique_eq_H` (under `Kval C a = 1` with `H` a `∨`-gate on
`a`'s `∧`-cone, every bad-`∨` gate for `a` has the same value as `H` — so in particular `H` is *the*
unique bad-`∨`, hence useful).  These pin down Wegener's "only one such `∨`-gate `H` exists"
situation for the residual Case B.

### Wegener's elimination scheme, steps (1)–(3.3) and Case A

The section “Wegener's elimination scheme (pp. 154–155), steps (1)–(3.3)” formalises the paper's
proof *verbatim*: `FirstOr C a g` is the paper's set `S` of first `∨`-gates on the `∧`-paths from
`x_a`; `exists_firstOr` is step (3.1) (`S ≠ ∅`, else `x_a = 0` makes the output `0`);
`two_firstOr_kval` is step (3.2) (two elements of `S` ⇒ `x_a = 0` eliminates two `∨`-gates, i.e.
`2 ≤ Kval C a`); `comb_or_unique_firstOr`/`comb_or_exactly_one_pred`/`scheme_essential_input`
are step (3.3) (the only remaining case is a unique `H`).  `andReach_of_inCone_lt` and
`not_inCone_of_not_andReach` derive the paper's “there is no path from `x_i` to `I`” from that
uniqueness, and `caseA_two_of_inCone_both` / `caseA_or_caseB_entry` / `scheme_dichotomy` complete the
paper's *Case A* (paths from `x_a` to both predecessors of `H` ⇒ `comb`) and isolate exactly the
*Case B* configuration (a missing path to one predecessor).  Case B is then closed by the *sound*
separation engine: `hsep_of_caseB` (no `x_a → out` path avoids the reached predecessor `J`) and
`caseB_contra_sep` (with `x_b = 0`, `J = 0` makes the output independent of `x_a`), packaged as
`comb_of_caseB`; `comb_assuming_hbJ` assembles the whole `comb` from the single remaining structural
fact that `x_b` `∧`-reaches `J` (Wegener's “path from `x_j` via `G` to `J`”), which
`andReach_b_of_andReach_gate0` supplies whenever `J` lies in the `∧`-cone of gate `0`'s output.

### `comb` as a shared-`D`-union statement (this session)

The counting identity `Kval_eq_sumOR` reads `Kval C i = #{∨-gates g : i ∈ D(g.arg₁) ∪ D(g.arg₂)}`.
So `comb` (`∃ i, 2 ≤ Kval C i`) is *exactly* the statement that two distinct `∨`-gates have
`D`-unions with a nonempty intersection.  Three lemmas make this explicit and reusable, all
axiom-clean:

* `comb_of_shared_union` — two distinct `∨`-gates whose `D`-unions both contain one input `x` give
  `2 ≤ Kval C x` (both are bad-`∨` gates for `x`), directly via `Kval_ge_two_of_two_pos`;
* `comb_of_useful_or_dead_output` — a *useful* `∨`-gate `G` (`n + G` reaches the output) whose output
  wire is dead at some input `a` gives `2 ≤ Kval C a`: since `D(n + G) = D(arg₁) ∩ D(arg₂)` for an
  `∨`-gate, `a` is dead at *both* arguments, so `caseA_two_of_dead_both` applies;
* `exists_shared_or_union_iff_comb` — the packaged predicate form (an intersecting-`D`-union pair
  among the `∨`-gates) feeding `comb`.

Empirically (truly-random `T_n^2`-circuits at `n = 3`, plus thousands of smaller generated ones) the
`∨`-gates of any correct circuit always have an intersecting `D`-union pair, while *arbitrary*
well-formed circuits frequently have pairwise-disjoint `∨`-unions — so this residue is genuinely the
`T_n^2` semantic content of the lower bound, not a combinatorial accident of the representation.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

open Cslib.Circuits
namespace ThreshMon
namespace Yao

namespace BCirc

variable {n : ℕ}

/-- The first gate of a nonempty well-formed circuit reads only variables: both its arguments are
strictly below `n`. -/
theorem gate_zero_args_lt {C : BCirc n} (hC : C.WF) (hpos : 0 < C.gates.length) :
    (C.gates.get ⟨0, hpos⟩).2.1 < n ∧ (C.gates.get ⟨0, hpos⟩).2.2 < n := by
  have h := hC.1 0 hpos
  simpa using h

/-- The first gate's two arguments are genuine input variables. -/
theorem gate_zero_args_are_inputs {C : BCirc n} (hC : C.WF) (hpos : 0 < C.gates.length) :
    ∃ a b : Fin n,
      (C.gates.get ⟨0, hpos⟩).2.1 = a.1 ∧ (C.gates.get ⟨0, hpos⟩).2.2 = b.1 := by
  obtain ⟨h1, h2⟩ := gate_zero_args_lt hC hpos
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩, rfl, rfl⟩

/-- Every gate's arguments are strictly earlier wires (the topological / straight-line-program
invariant, restated per gate). -/
theorem gate_args_lt {C : BCirc n} (hC : C.WF) {g : ℕ} (hg : g < C.gates.length) :
    (C.gates.get ⟨g, hg⟩).2.1 < n + g ∧ (C.gates.get ⟨g, hg⟩).2.2 < n + g :=
  hC.1 g hg

end BCirc

namespace RSt

variable {n : ℕ}

/-- `D`-set propagation through an `∧`-gate: the output is dead at `u_i` iff some argument is. -/
theorem Dset_gate_and (C : BCirc n) (hC : C.WF) {g : ℕ} (hg : g < C.gates.length)
    (hand : (C.gates.get ⟨g, hg⟩).1 = GateOp.and) (i : Fin n) :
    i ∈ Dset C (n + g) ↔
      i ∈ Dset C (C.gates.get ⟨g, hg⟩).2.1 ∨ i ∈ Dset C (C.gates.get ⟨g, hg⟩).2.2 := by
  rw [mem_Dset, mem_Dset, mem_Dset, BCirc.evW_gate C hC (uPt i) g hg, hand]
  simp only [gapp_and, Bool.and_eq_false_iff]

/-- `D`-set propagation through a `∨`-gate: the output is dead at `u_i` iff both arguments are. -/
theorem Dset_gate_or (C : BCirc n) (hC : C.WF) {g : ℕ} (hg : g < C.gates.length)
    (hor : (C.gates.get ⟨g, hg⟩).1 = GateOp.or) (i : Fin n) :
    i ∈ Dset C (n + g) ↔
      i ∈ Dset C (C.gates.get ⟨g, hg⟩).2.1 ∧ i ∈ Dset C (C.gates.get ⟨g, hg⟩).2.2 := by
  rw [mem_Dset, mem_Dset, mem_Dset, BCirc.evW_gate C hC (uPt i) g hg, hor]
  simp only [gapp_or, Bool.or_eq_false_iff]


variable {n : ℕ}

/-- **Dead wires are reached.**  Every wire of a monotone circuit takes value `true` at the
all-true input (`evW_all_true`), so a wire that is `false` at the top point `u_i` must genuinely
depend on coordinate `i`: by cone-locality `x_i` reaches it.  This bridges the `D`-set bookkeeping
(`D(w) ∋ i`) to the forward reachability relation `InCone`. -/
theorem dead_reaches (C : BCirc n) (hC : C.WF) {i : Fin n} {w : ℕ}
    (hw : w < n + C.gates.length) (hdead : BCirc.evW C (uPt i) w = false) :
    InCone C i.1 w := by
  by_contra hnot
  have hall : BCirc.evW C (uPt i) w = BCirc.evW C (fun _ => true) w := by
    apply evW_congr_cone C hC w hw
    intro j hjc
    have hji : j ≠ i := by rintro rfl; exact hnot hjc
    simp [uPt, hji]
  rw [hall, BCirc.evW_all_true C hC hw] at hdead
  exact Bool.noConfusion hdead

/-- `D`-set membership implies the corresponding input reaches the wire (any gate-output wire). -/
theorem mem_Dset_cone (C : BCirc n) (hC : C.WF) {i : Fin n} {w : ℕ}
    (hw : w < n + C.gates.length) (h : i ∈ Dset C w) : InCone C i.1 w :=
  dead_reaches C hC hw ((mem_Dset C w i).mp h)


variable {n : ℕ}

/-- `InCone` is monotone in the wire index: it only ever moves forward. -/
theorem InCone.le {C : BCirc n} (hC : C.WF) {a b : ℕ} (h : InCone C a b) : a ≤ b := by
  induction h with
  | input => exact le_refl _
  | arg1 hg _ ih => have := (hC.1 _ hg).1; omega
  | arg2 hg _ ih => have := (hC.1 _ hg).2; omega


theorem evW_eq_of_only (C : BCirc n) (hC : C.WF) (x x' : Fin n → Bool)
    {a : Fin n} {g0 : ℕ} (hg0 : g0 < C.gates.length)
    (honly : ∀ (g : Fin C.gates.length),
      (C.gates.get g).2.1 = a.1 ∨ (C.gates.get g).2.2 = a.1 → g.val = g0)
    (hagree : ∀ j : Fin n, j ≠ a → x j = x' j)
    (hg0eq : BCirc.evW C x (n + g0) = BCirc.evW C x' (n + g0)) :
    ∀ w, n ≤ w → w < n + C.gates.length → BCirc.evW C x w = BCirc.evW C x' w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hwn hwlen
    set g := w - n with hgdef
    have hgn : w = n + g := by omega
    have hg : g < C.gates.length := by omega
    rw [hgn]
    by_cases hgg : g = g0
    · subst hgg; exact hg0eq
    · rw [BCirc.evW_gate C hC x g hg, BCirc.evW_gate C hC x' g hg]
      congr 1
      · have ha1lt : (C.gates.get ⟨g, hg⟩).2.1 < w := by rw [hgn]; exact (hC.1 g hg).1
        have hne : (C.gates.get ⟨g, hg⟩).2.1 ≠ a.1 := by
          intro h; exact hgg (honly ⟨g, hg⟩ (Or.inl h))
        by_cases hin : (C.gates.get ⟨g, hg⟩).2.1 < n
        · rw [RSt.evW_input C hin, RSt.evW_input C hin]
          exact hagree ⟨_, hin⟩ (fun h => hne (congrArg Fin.val h))
        · have hge : n ≤ (C.gates.get ⟨g, hg⟩).2.1 := Nat.le_of_not_lt hin
          exact ih _ ha1lt hge (by omega)
      · have ha2lt : (C.gates.get ⟨g, hg⟩).2.2 < w := by rw [hgn]; exact (hC.1 g hg).2
        have hne : (C.gates.get ⟨g, hg⟩).2.2 ≠ a.1 := by
          intro h; exact hgg (honly ⟨g, hg⟩ (Or.inr h))
        by_cases hin : (C.gates.get ⟨g, hg⟩).2.2 < n
        · rw [RSt.evW_input C hin, RSt.evW_input C hin]
          exact hagree ⟨_, hin⟩ (fun h => hne (congrArg Fin.val h))
        · have hge : n ≤ (C.gates.get ⟨g, hg⟩).2.2 := Nat.le_of_not_lt hin
          exact ih _ ha2lt hge (by omega)


theorem weight_eq_of_agree_off {n} (x x' : Fin n → Bool) (a : Fin n)
    (h : ∀ j, j ≠ a → x j = x' j) (ha : x a = x' a) : weight x = weight x' := by
  unfold weight
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : j = a
  · subst hj; rw [ha]
  · rw [h j hj]

theorem weight_eq_of_agree_off' {n} (x x' : Fin n → Bool) (a : Fin n)
    (h : ∀ j, j ≠ a → x j = x' j) (hxa : x a = true) (hxa' : x' a = false) :
    weight x = weight x' + 1 := by
  unfold weight
  have key : (Finset.univ.filter (fun i => x i = true))
      = insert a (Finset.univ.filter (fun i => x' i = true ∧ i ≠ a)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hj : j = a
    · subst hj; simp [hxa, hxa']
    · rw [h j hj]; constructor
      · intro hh; exact Or.inr ⟨hh, hj⟩
      · intro hh; rcases hh with hh | ⟨hh, _⟩
        · exact absurd hh hj
        · exact hh
  have key2 : (Finset.univ.filter (fun i => x' i = true))
      = Finset.univ.filter (fun i => x' i = true ∧ i ≠ a) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hh; exact ⟨hh, by rintro hja; subst hja; rw [hxa'] at hh; exact Bool.noConfusion hh⟩
    · intro ⟨hh, _⟩; exact hh
  rw [key, key2]
  rw [Finset.card_insert_of_notMem (by simp)]



theorem weight_two {n} (x : Fin n → Bool) (a c : Fin n) (hac : a ≠ c)
    (ha : x a = true) (hc : x c = true)
    (hrest : ∀ j, j ≠ a → j ≠ c → x j = false) : weight x = 2 := by
  unfold weight
  have : (Finset.univ.filter (fun i => x i = true)) = ({a, c} : Finset (Fin n)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hj
      by_cases h1 : j = a
      · exact Or.inl h1
      · by_cases h2 : j = c
        · exact Or.inr h2
        · rw [hrest j h1 h2] at hj; exact Bool.noConfusion hj
    · intro hh; rcases hh with h | h <;> (rw [h]; assumption)
  rw [this, Finset.card_pair hac]

theorem weight_one {n} (x : Fin n → Bool) (c : Fin n)
    (hc : x c = true) (hrest : ∀ j, j ≠ c → x j = false) : weight x = 1 := by
  unfold weight
  have : (Finset.univ.filter (fun i => x i = true)) = ({c} : Finset (Fin n)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj; by_contra h; rw [hrest j h] at hj; exact Bool.noConfusion hj
    · intro h; rw [h]; exact hc
  rw [this, Finset.card_singleton]

theorem threshold_two_true {n} (x : Fin n → Bool) (h : 2 ≤ weight x) : threshold n 2 x = true := by
  unfold threshold; rw [decide_eq_true_eq]; exact h
theorem threshold_two_false {n} (x : Fin n → Bool) (h : weight x < 2) : threshold n 2 x = false := by
  unfold threshold; rw [decide_eq_false_iff_not]; omega

theorem exists_third {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
  have h1 : ((Finset.univ : Finset (Fin n)).erase a).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  have h2 : b ∈ (Finset.univ : Finset (Fin n)).erase a := by
    rw [Finset.mem_erase]; exact ⟨hab.symm, Finset.mem_univ b⟩
  have h3 : (((Finset.univ : Finset (Fin n)).erase a).erase b).card = n - 1 - 1 := by
    rw [Finset.card_erase_of_mem h2, h1]
  have hpos : 0 < (((Finset.univ : Finset (Fin n)).erase a).erase b).card := by rw [h3]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_erase, Finset.mem_erase] at hc
  exact ⟨c, hc.2.1, hc.1⟩

theorem out_ge_n {n : ℕ} (C : BCirc n) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) : n ≤ C.out := by
  by_contra hlt
  push_neg at hlt
  let x : Fin n → Bool := fun j => decide (j.1 = C.out)
  have hxo : x ⟨C.out, hlt⟩ = true := by simp [x]
  have hxbeval : BCirc.beval C x = true := by
    unfold BCirc.beval
    rw [show (BCirc.valList C x).getD C.out false = BCirc.evW C x C.out from rfl]
    rw [RSt.evW_input C hlt, hxo]
  have hw : weight x = 1 := by
    apply weight_one x ⟨C.out, hlt⟩ hxo
    intro j hj
    simp only [x]; rw [decide_eq_false_iff_not]; intro h; exact hj (Fin.ext h)
  have hthr : threshold n 2 x = false := by unfold threshold; rw [hw]; simp
  rw [hcomp x] at hxbeval
  rw [hthr] at hxbeval
  exact Bool.noConfusion hxbeval

/-- Wegener's outdegree step. -/
theorem not_only_reader {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {g0 : ℕ} (hg0 : g0 < C.gates.length)
    (harg1 : (C.gates.get ⟨g0, hg0⟩).2.1 < n) (harg2 : (C.gates.get ⟨g0, hg0⟩).2.2 < n)
    (hne : (C.gates.get ⟨g0, hg0⟩).2.1 ≠ (C.gates.get ⟨g0, hg0⟩).2.2)
    (honly : ∀ (g : Fin C.gates.length),
      (C.gates.get g).2.1 = (C.gates.get ⟨g0, hg0⟩).2.1 ∨
      (C.gates.get g).2.2 = (C.gates.get ⟨g0, hg0⟩).2.1 → g.val = g0) :
    False := by
  obtain ⟨a, ha⟩ : ∃ a : Fin n, a.1 = (C.gates.get ⟨g0, hg0⟩).2.1 := ⟨⟨_, harg1⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n, b.1 = (C.gates.get ⟨g0, hg0⟩).2.2 := ⟨⟨_, harg2⟩, rfl⟩
  have hab : a ≠ b := by rintro rfl; exact hne (by rw [← ha, ← hb])
  obtain ⟨c, hca, hcb⟩ := exists_third hn hab
  have houtn : n ≤ C.out := out_ge_n C hn hcomp
  -- The two inputs. We define based on the operator of g0.
  set op := (C.gates.get ⟨g0, hg0⟩).1 with hop
  -- generic step: if x,x' agree off a and give same g0 value, then same output.
  have honly' : ∀ (g : Fin C.gates.length),
      (C.gates.get g).2.1 = a.1 ∨ (C.gates.get g).2.2 = a.1 → g.val = g0 := by
    intro gg hg
    apply honly gg
    rw [← ha]; exact hg
  have key : ∀ (x x' : Fin n → Bool), (∀ j, j ≠ a → x j = x' j) →
      (BCirc.evW C x (n + g0) = BCirc.evW C x' (n + g0)) → ∀ w, n ≤ w → w < n + C.gates.length →
      BCirc.evW C x w = BCirc.evW C x' w := by
    intro x x' hag heq
    apply evW_eq_of_only C hC x x' hg0 honly' hag heq
  -- g0's value at a given input vector: gapp op (x a) (x b)
  have g0val : ∀ (x : Fin n → Bool), BCirc.evW C x (n + g0)
      = gapp op (x a) (x b) := by
    intro x
    rw [BCirc.evW_gate C hC x g0 hg0]
    congr 1
    · rw [RSt.evW_input C harg1]; congr 1; exact (Fin.ext ha).symm
    · rw [RSt.evW_input C harg2]; congr 1; exact (Fin.ext hb).symm
  -- Case split on op
  rcases hop2 : op with _ | _
  · -- AND case: x = {a,c}, x' = {c}; b false in both
    let x : Fin n → Bool := fun j => decide (j = a ∨ j = c)
    let x' : Fin n → Bool := fun j => decide (j = c)
    have hagree : ∀ j, j ≠ a → x j = x' j := by
      intro j hj
      simp only [x, x']
      by_cases hjc : j = c
      · rw [hjc]; simp
      · have hja : ¬ (j = a ∨ j = c) := by
          rintro (h | h); exact hj h; exact hjc h
        rw [decide_eq_false_iff_not.mpr hja, decide_eq_false_iff_not.mpr hjc]
    have hg0eq : BCirc.evW C x (n + g0) = BCirc.evW C x' (n + g0) := by
      rw [g0val x, g0val x', hop2]
      -- AND: x b = false, x' b = false (b != a, b != c)
      have hxb : x b = false := by
        simp only [x, decide_eq_false_iff_not]; rintro (h | h); exact hab h.symm; exact hcb h.symm
      have hxb' : x' b = false := by
        simp only [x', decide_eq_false_iff_not]; exact (fun h => hcb h.symm)
      rw [hxb, hxb']; simp
    have hw_eq : BCirc.beval C x = BCirc.beval C x' := by
      unfold BCirc.beval
      exact key x x' hagree hg0eq C.out houtn hC.2
    -- weights: x has {a,c}=2, x' has {c}=1
    have hwx : weight x = 2 := by
      apply weight_two x a c (fun h => hca h.symm)
      · simp [x]
      · simp [x]
      · intro j hja hjc
        simp only [x, decide_eq_false_iff_not]; rintro (h | h); exact hja h; exact hjc h
    have hwx' : weight x' = 1 := by
      apply weight_one x' c
      · simp [x']
      · intro j hj; simp only [x', decide_eq_false_iff_not]; exact hj
    have hthrx : threshold n 2 x = true := by
      apply threshold_two_true; rw [hwx]
    have hthrx' : threshold n 2 x' = false := by
      apply threshold_two_false; rw [hwx']; norm_num
    have e1 := hcomp x; have e2 := hcomp x'
    rw [hthrx] at e1; rw [hthrx'] at e2
    rw [e2] at hw_eq
    rw [hw_eq] at e1
    exact Bool.noConfusion e1
  · -- OR case: x = {a,b}, x' = {b}; b true in both
    let x : Fin n → Bool := fun j => decide (j = a ∨ j = b)
    let x' : Fin n → Bool := fun j => decide (j = b)
    have hagree : ∀ j, j ≠ a → x j = x' j := by
      intro j hj
      simp only [x, x']
      by_cases hjb : j = b
      · rw [hjb]; simp
      · have hja : ¬ (j = a ∨ j = b) := by
          rintro (h | h); exact hj h; exact hjb h
        rw [decide_eq_false_iff_not.mpr hja, decide_eq_false_iff_not.mpr hjb]
    have hg0eq : BCirc.evW C x (n + g0) = BCirc.evW C x' (n + g0) := by
      rw [g0val x, g0val x', hop2]
      have hxb : x b = true := by simp [x]
      have hxb' : x' b = true := by simp [x']
      rw [hxb, hxb']; simp
    have hw_eq : BCirc.beval C x = BCirc.beval C x' := by
      unfold BCirc.beval
      exact key x x' hagree hg0eq C.out houtn hC.2
    have hwx : weight x = 2 := by
      apply weight_two x a b hab
      · simp [x]
      · simp [x]
      · intro j hja hjb
        simp only [x, decide_eq_false_iff_not]; rintro (h | h); exact hja h; exact hjb h
    have hwx' : weight x' = 1 := by
      apply weight_one x' b
      · simp [x']
      · intro j hj; simp only [x', decide_eq_false_iff_not]; exact hj
    have hthrx : threshold n 2 x = true := by apply threshold_two_true; rw [hwx]
    have hthrx' : threshold n 2 x' = false := by apply threshold_two_false; rw [hwx']; norm_num
    have h1 := hcomp x; have h2 := hcomp x'
    rw [hthrx] at h1; rw [hthrx'] at h2
    rw [hw_eq] at h1
    rw [h1] at h2
    exact Bool.noConfusion h2



theorem arg_has_other_reader {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {g0 : ℕ} (hg0 : g0 < C.gates.length)
    (harg1 : (C.gates.get ⟨g0, hg0⟩).2.1 < n) (harg2 : (C.gates.get ⟨g0, hg0⟩).2.2 < n)
    (hne : (C.gates.get ⟨g0, hg0⟩).2.1 ≠ (C.gates.get ⟨g0, hg0⟩).2.2) :
    ∃ (h : Fin C.gates.length), h.val ≠ g0 ∧
      ((C.gates.get h).2.1 = (C.gates.get ⟨g0, hg0⟩).2.1 ∨
       (C.gates.get h).2.2 = (C.gates.get ⟨g0, hg0⟩).2.1) := by
  by_contra hcon
  apply not_only_reader C hC hn hcomp hg0 harg1 harg2 hne
  intro g hg
  by_contra hne'
  exact hcon ⟨g, hne', hg⟩



/-- `InCone` is transitive (a wire reaching `b` and `b` reaching `c` gives `a` reaching `c`). -/
theorem InCone.trans {C : BCirc n} {a b c : ℕ} (h1 : InCone C a b) (h2 : InCone C b c) :
    InCone C a c := by
  induction h2 generalizing a with
  | input => exact h1
  | arg1 hg h ih => exact InCone.arg1 hg (ih h1)
  | arg2 hg h ih => exact InCone.arg2 hg (ih h1)

/-- If OR gate `g` reads wire `w` and `i ∈ D(w)`, then `i` lies in `g`'s `D`-union
(so `g` is a bad-OR for `i`). -/
theorem mem_S_of_mem_Dset_arg {n : ℕ} (C : BCirc n) {g : GateOp × ℕ × ℕ} (hg : g ∈ C.gates)
    (hor : g.1 = GateOp.or) {i : Fin n} {w : ℕ}
    (harg : g.2.1 = w ∨ g.2.2 = w) (hd : i ∈ Dset C w) :
    i ∈ (Dset C g.2.1 ∪ Dset C g.2.2) := by
  rw [Finset.mem_union]; rcases harg with hh1 | hh2
  · left; rw [hh1]; exact hd
  · right; rw [hh2]; exact hd

/-- Two distinct OR gates both reading input `a` directly give `Kval a ≥ 2`. -/
theorem Kval_two_of_two_or_readers {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) {a : Fin n}
    {g1 g2 : GateOp × ℕ × ℕ} (hg1 : g1 ∈ C.gates) (hg2 : g2 ∈ C.gates)
    (hor1 : g1.1 = GateOp.or) (hor2 : g2.1 = GateOp.or) (hne : g1 ≠ g2)
    (h1 : g1.2.1 = a.1 ∨ g1.2.2 = a.1) (h2 : g2.2.1 = a.1 ∨ g2.2.2 = a.1) :
    2 ≤ Kval C a := by
  apply Kval_two_of_shared C hC hn a hg1 hg2 hor1 hor2 hne
  · rw [Finset.mem_union]; rcases h1 with h | h <;> [left; right] <;> rw [h, Dset_input_eq_singleton] <;> simp
  · rw [Finset.mem_union]; rcases h2 with h | h <;> [left; right] <;> rw [h, Dset_input_eq_singleton] <;> simp

/-- A bad-OR for input `a` exists (the frontier `∨`-gate on any path from `x_a` to the output). -/
theorem frontier_from_input {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) (a : Fin n) :
    ∃ h : Fin C.gates.length, isBadOr C a (C.gates.get h) = true := by
  have hdead : DeadAt C a a.1 := by unfold DeadAt; rw [RSt.evW_input C a.2]; simp [uPt]
  have hcone := inCone_out_of_computes C hC hn hcomp a
  have hlive : ¬ DeadAt C a C.out := by unfold DeadAt; rw [out_live C hn hcomp a]; simp
  exact exists_bad_or C hC a hdead hcone hlive

/-- The output wire of an AND gate reading `a` is dead at `u_a`. -/
theorem dead_and_output {n : ℕ} (C : BCirc n) (hC : C.WF) {g0 : ℕ} (hg0 : g0 < C.gates.length)
    (hand : (C.gates.get ⟨g0, hg0⟩).1 = GateOp.and) {a : Fin n}
    (harg : (C.gates.get ⟨g0, hg0⟩).2.1 = a.1 ∨ (C.gates.get ⟨g0, hg0⟩).2.2 = a.1) :
    DeadAt C a (n + g0) := by
  unfold DeadAt
  rw [BCirc.evW_gate C hC (uPt a) g0 hg0, hand]
  rcases harg with h|h
  · rw [h, RSt.evW_input C a.2]; simp [uPt]
  · rw [h, RSt.evW_input C a.2]; simp [uPt]

theorem two_le_filter_length_of_pos {α} (l : List α) (p : α → Bool)
    {g1 g2 : ℕ} (h1 : g1 < l.length) (h2 : g2 < l.length) (hne : g1 ≠ g2)
    (hb1 : p (l.get ⟨g1, h1⟩) = true) (hb2 : p (l.get ⟨g2, h2⟩) = true) :
    2 ≤ (l.filter p).length := by
  induction l generalizing g1 g2 with
  | nil => simp at h1
  | cons x t ih =>
    rw [List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ite_false]
      have hg1 : g1 ≠ 0 := by
        rintro rfl
        have hg0 : (x::t).get ⟨(0:ℕ), h1⟩ = x := by simp
        rw [hg0] at hb1; rw [hp] at hb1; exact Bool.noConfusion hb1
      have hg2 : g2 ≠ 0 := by
        rintro rfl
        have hg0 : (x::t).get ⟨(0:ℕ), h2⟩ = x := by simp
        rw [hg0] at hb2; rw [hp] at hb2; exact Bool.noConfusion hb2
      have h1' : g1 - 1 < t.length := by simp only [List.length_cons] at h1; omega
      have h2' : g2 - 1 < t.length := by simp only [List.length_cons] at h2; omega
      have hb1' : p (t.get ⟨g1-1, h1'⟩) = true := by
        have : (x::t).get ⟨g1, h1⟩ = t.get ⟨g1-1, h1'⟩ := by
          simp only [List.get_eq_getElem, List.getElem_cons]; rw [dite_eq_right (by simpa using hg1)]
        rw [← this]; exact hb1
      have hb2' : p (t.get ⟨g2-1, h2'⟩) = true := by
        have : (x::t).get ⟨g2, h2⟩ = t.get ⟨g2-1, h2'⟩ := by
          simp only [List.get_eq_getElem, List.getElem_cons]; rw [dite_eq_right (by simpa using hg2)]
        rw [← this]; exact hb2
      exact ih h1' h2' (by omega) hb1' hb2'
    · simp only [List.length_cons]
      by_cases hg1 : g1 = 0
      · subst hg1
        have hg2 : g2 ≠ 0 := Ne.symm hne
        have h2' : g2 - 1 < t.length := by simp only [List.length_cons] at h2 ⊢; omega
        have hb2' : p (t.get ⟨g2-1, h2'⟩) = true := by
          have : (x::t).get ⟨g2, h2⟩ = t.get ⟨g2-1, h2'⟩ := by
            simp only [List.get_eq_getElem, List.getElem_cons]; rw [dite_eq_right (by simpa using hg2)]
          rw [← this]; exact hb2
        have hpos : 0 < (t.filter p).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨List.get_mem _ _, hb2'⟩)
        show 2 ≤ (t.filter p).length + 1; omega
      · by_cases hg2 : g2 = 0
        · subst hg2
          have h1' : g1 - 1 < t.length := by simp only [List.length_cons] at h1 ⊢; omega
          have hb1' : p (t.get ⟨g1-1, h1'⟩) = true := by
            have : (x::t).get ⟨g1, h1⟩ = t.get ⟨g1-1, h1'⟩ := by
              simp only [List.get_eq_getElem, List.getElem_cons]; rw [dite_eq_right (by simpa using hg1)]
            rw [← this]; exact hb1
          have hpos : 0 < (t.filter p).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨List.get_mem _ _, hb1'⟩)
          show 2 ≤ (t.filter p).length + 1; omega
        · have h1' : g1 - 1 < t.length := by simp only [List.length_cons] at h1 ⊢; omega
          have h2' : g2 - 1 < t.length := by simp only [List.length_cons] at h2 ⊢; omega
          have hb1' : p (t.get ⟨g1-1, h1'⟩) = true := by
            have : (x::t).get ⟨g1, h1⟩ = t.get ⟨g1-1, h1'⟩ := by
              simp only [List.get_eq_getElem, List.getElem_cons]; rw [dite_eq_right (by simpa using hg1)]
            rw [← this]; exact hb1
          have hb2' : p (t.get ⟨g2-1, h2'⟩) = true := by
            have : (x::t).get ⟨g2, h2⟩ = t.get ⟨g2-1, h2'⟩ := by
              simp only [List.get_eq_getElem, List.getElem_cons]; rw [dite_eq_right (by simpa using hg2)]
            rw [← this]; exact hb2
          have hih := ih h1' h2' (by omega) hb1' hb2'
          show 2 ≤ (t.filter p).length + 1; omega

theorem Kval_ge_two_of_two_pos {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) (i : Fin n)
    {g1 g2 : ℕ} (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length) (hne : g1 ≠ g2)
    (hb1 : isBadOr C i (C.gates.get ⟨g1, hg1⟩) = true)
    (hb2 : isBadOr C i (C.gates.get ⟨g2, hg2⟩) = true) :
    2 ≤ Kval C i := by
  rw [Kval_eq_bad C hC hn i]
  exact two_le_filter_length_of_pos C.gates (isBadOr C i) hg1 hg2 hne hb1 hb2

theorem InCone.trans1 {C : BCirc n} {a b c : ℕ} (h1 : InCone C a b) (h2 : InCone C b c) :
    InCone C a c := by
  induction h2 generalizing a with
  | input => exact h1
  | arg1 hg h ih => exact InCone.arg1 hg (ih h1)
  | arg2 hg h ih => exact InCone.arg2 hg (ih h1)

theorem exists_badOr_ge {n : ℕ} (C : BCirc n) (hC : C.WF) (i : Fin n) {w : ℕ}
    (hwd : DeadAt C i w) {v : ℕ} (hc : InCone C w v) (hv : ¬ DeadAt C i v) :
    ∃ g : Fin C.gates.length, isBadOr C i (C.gates.get g) = true ∧ w ≤ n + g.val := by
  induction hc with
  | input => exact absurd hwd hv
  | @arg1 g hg h ih =>
    by_cases hdead : DeadAt C i (C.gates.get ⟨g, hg⟩).2.1
    · exact ⟨⟨g, hg⟩, gate_dead_arg_isBad C hC i hg hv (Or.inl hdead), Nat.le_trans (InCone.le hC h) (Nat.le_of_lt (hC.1 g hg).1)⟩
    · obtain ⟨gg, hbad, hge⟩ := ih hdead; exact ⟨gg, hbad, by omega⟩
  | @arg2 g hg h ih =>
    by_cases hdead : DeadAt C i (C.gates.get ⟨g, hg⟩).2.2
    · exact ⟨⟨g, hg⟩, gate_dead_arg_isBad C hC i hg hv (Or.inr hdead), Nat.le_trans (InCone.le hC h) (Nat.le_of_lt (hC.1 g hg).2)⟩
    · obtain ⟨gg, hbad, hge⟩ := ih hdead; exact ⟨gg, hbad, by omega⟩

theorem second_badOr {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {a : Fin n} {h : ℕ} (hh : h < C.gates.length) (hne0 : h ≠ 0)
    (hreads : (C.gates.get ⟨h, hh⟩).2.1 = a.1 ∨ (C.gates.get ⟨h, hh⟩).2.2 = a.1)
    (hcone : InCone C (n + h) C.out) :
    ∃ H : Fin C.gates.length, isBadOr C a (C.gates.get H) = true ∧ H.val ≠ 0 := by
  have hout : n ≤ C.out := out_ge_n C hn hcomp
  rcases horh : (C.gates.get ⟨h, hh⟩).1 with _ | _
  · have hdead : DeadAt C a (n + h) := by
      unfold DeadAt; rw [BCirc.evW_gate C hC (uPt a) h hh, horh]
      rcases hreads with hh1 | hh2
      · rw [hh1, RSt.evW_input C a.2]; simp [uPt]
      · rw [hh2, RSt.evW_input C a.2]; simp [uPt]
    have hlive : ¬ DeadAt C a C.out := by unfold DeadAt; rw [out_live C hn hcomp a]; simp
    obtain ⟨H, hbad, hge⟩ := exists_badOr_ge C hC a hdead hcone hlive
    exact ⟨H, hbad, by omega⟩
  · have hbad : isBadOr C a (C.gates.get ⟨h, hh⟩) = true := by
      unfold isBadOr; rw [horh]; simp only [decide_true, Bool.true_and]
      rcases hreads with hh1 | hh2
      · rw [Bool.or_eq_true]; left; rw [hh1, RSt.evW_input C a.2]; simp [uPt]
      · rw [Bool.or_eq_true]; right; rw [hh2, RSt.evW_input C a.2]; simp [uPt]
    exact ⟨⟨h, hh⟩, hbad, hne0⟩

theorem or_gate0_arg_kval_two {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    (hpos : 0 < C.gates.length)
    {a b : Fin n} (hab : a ≠ b)
    (hor : (C.gates.get ⟨0, hpos⟩).1 = GateOp.or)
    (ha : (C.gates.get ⟨0, hpos⟩).2.1 = a.1) (hb : (C.gates.get ⟨0, hpos⟩).2.2 = b.1)
    {h : ℕ} (hh : h < C.gates.length) (hne0 : h ≠ 0)
    (hreads : (C.gates.get ⟨h, hh⟩).2.1 = a.1 ∨ (C.gates.get ⟨h, hh⟩).2.2 = a.1)
    (hcone : InCone C (n + h) C.out) :
    2 ≤ Kval C a := by
  have hbad0 : isBadOr C a (C.gates.get ⟨0, hpos⟩) = true := by
    unfold isBadOr; rw [hor]; simp only [decide_true, Bool.true_and]
    rw [Bool.or_eq_true]; left; rw [ha, RSt.evW_input C a.2]; simp [uPt]
  obtain ⟨H, hbadH, hHne0⟩ := second_badOr C hC hn hcomp hh hne0 hreads hcone
  exact Kval_ge_two_of_two_pos C hC (by omega) a hpos H.isLt (Ne.symm hHne0) hbad0 hbadH


theorem beval_indep_of_single {n : ℕ} (C : BCirc n) (hC : C.WF) (hout : n ≤ C.out)
    {a : Fin n} {g0 : ℕ} (hg0 : g0 < C.gates.length)
    (hpriv : ∀ (g : ℕ) (hg : g < C.gates.length),
      ((C.gates.get ⟨g, hg⟩).2.1 = a.1 ∨ (C.gates.get ⟨g, hg⟩).2.2 = a.1) →
      g ≠ g0 → ¬ InCone C (n + g) C.out)
    (x x' : Fin n → Bool) (hagree : ∀ j, j ≠ a → x j = x' j)
    (hg0eq : BCirc.evW C x (n + g0) = BCirc.evW C x' (n + g0)) :
    BCirc.beval C x = BCirc.beval C x' := by
  have key : ∀ w, n ≤ w → w < n + C.gates.length →
      InCone C w C.out → w ≠ a.1 → BCirc.evW C x w = BCirc.evW C x' w := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hwn hwlen hcone hne
      set g := w - n with hgdef
      have hgn : w = n + g := by omega
      have hg : g < C.gates.length := by omega
      by_cases hgg : g = g0
      · subst hgg; rw [hgn]; exact hg0eq
      · rw [hgn, BCirc.evW_gate C hC x g hg, BCirc.evW_gate C hC x' g hg]
        congr 1
        · have hlt : (C.gates.get ⟨g, hg⟩).2.1 < w := by rw [hgn]; exact (hC.1 g hg).1
          by_cases ha1 : (C.gates.get ⟨g, hg⟩).2.1 < n
          · rw [RSt.evW_input C ha1, RSt.evW_input C ha1]
            apply hagree
            intro heq
            exact hpriv g hg (Or.inl (congrArg Fin.val heq)) hgg (by rw [← hgn]; exact hcone)
          · push_neg at ha1
            have hcon' : InCone C (C.gates.get ⟨g, hg⟩).2.1 C.out :=
              InCone.trans1 (InCone.arg1 hg (InCone.input (C.gates.get ⟨g, hg⟩).2.1)) (by rw [← hgn]; exact hcone)
            have hne' : (C.gates.get ⟨g, hg⟩).2.1 ≠ a.1 := by
              intro heq; exact hpriv g hg (Or.inl heq) hgg (by rw [← hgn]; exact hcone)
            have hlen' : (C.gates.get ⟨g, hg⟩).2.1 < n + C.gates.length := by have := (hC.1 g hg).1; omega
            exact ih _ hlt ha1 hlen' hcon' hne'
        · have hlt : (C.gates.get ⟨g, hg⟩).2.2 < w := by rw [hgn]; exact (hC.1 g hg).2
          by_cases ha2 : (C.gates.get ⟨g, hg⟩).2.2 < n
          · rw [RSt.evW_input C ha2, RSt.evW_input C ha2]
            apply hagree
            intro heq
            exact hpriv g hg (Or.inr (congrArg Fin.val heq)) hgg (by rw [← hgn]; exact hcone)
          · push_neg at ha2
            have hcon' : InCone C (C.gates.get ⟨g, hg⟩).2.2 C.out :=
              InCone.trans1 (InCone.arg2 hg (InCone.input (C.gates.get ⟨g, hg⟩).2.2)) (by rw [← hgn]; exact hcone)
            have hne' : (C.gates.get ⟨g, hg⟩).2.2 ≠ a.1 := by
              intro heq; exact hpriv g hg (Or.inr heq) hgg (by rw [← hgn]; exact hcone)
            have hlen' : (C.gates.get ⟨g, hg⟩).2.2 < n + C.gates.length := by have := (hC.1 g hg).2; omega
            exact ih _ hlt ha2 hlen' hcon' hne'
  have hne_out : C.out ≠ a.1 := by omega
  have := key C.out hout hC.2 (InCone.input _) hne_out
  unfold BCirc.beval; exact this


theorem exists_incone_reader_of_gate0 {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    (hpos : 0 < C.gates.length)
    {a b : Fin n} (hab : a ≠ b)
    (ha : (C.gates.get ⟨0, hpos⟩).2.1 = a.1) (hb : (C.gates.get ⟨0, hpos⟩).2.2 = b.1) :
    ∃ (h : ℕ) (hh : h < C.gates.length), h ≠ 0 ∧
      ((C.gates.get ⟨h, hh⟩).2.1 = a.1 ∨ (C.gates.get ⟨h, hh⟩).2.2 = a.1) ∧
      InCone C (n + h) C.out := by
  by_contra hcon
  -- hcon: no such h. In particular all readers g!=0 of a don't reach out.
  have hpriv : ∀ (g : ℕ) (hg : g < C.gates.length),
      ((C.gates.get ⟨g, hg⟩).2.1 = a.1 ∨ (C.gates.get ⟨g, hg⟩).2.2 = a.1) →
      g ≠ 0 → ¬ InCone C (n + g) C.out := by
    intro g hg hr hg0 hc
    exact hcon ⟨g, hg, hg0, hr, hc⟩
  have hout : n ≤ C.out := out_ge_n C hn hcomp
  obtain ⟨c, hca, hcb⟩ := exists_third hn hab
  set op := (C.gates.get ⟨0, hpos⟩).1 with hop
  have g0val : ∀ (x : Fin n → Bool), BCirc.evW C x (n + 0)
      = gapp op (x a) (x b) := by
    intro x
    rw [BCirc.evW_gate C hC x 0 hpos]
    rw [ha, hb]
    congr 1
    · rw [RSt.evW_input C a.2]
    · rw [RSt.evW_input C b.2]
  rcases hop2 : op with _ | _
  · -- AND: x={a,c}, x'={c}, b false
    let x : Fin n → Bool := fun j => decide (j = a ∨ j = c)
    let x' : Fin n → Bool := fun j => decide (j = c)
    have hagree : ∀ j, j ≠ a → x j = x' j := by
      intro j hj; simp only [x, x']
      by_cases hjc : j = c
      · rw [hjc]; simp
      · have hja : ¬ (j = a ∨ j = c) := by rintro (h|h); exact hj h; exact hjc h
        rw [decide_eq_false_iff_not.mpr hja, decide_eq_false_iff_not.mpr hjc]
    have hg0eq : BCirc.evW C x (n + 0) = BCirc.evW C x' (n + 0) := by
      rw [g0val x, g0val x', hop2]
      have hxb : x b = false := by simp only [x, decide_eq_false_iff_not]; rintro (h|h); exact hab h.symm; exact hcb h.symm
      have hxb' : x' b = false := by simp only [x', decide_eq_false_iff_not]; exact (fun h => hcb h.symm)
      rw [hxb, hxb']; simp
    have hbev := beval_indep_of_single C hC hout hpos hpriv x x' hagree hg0eq
    have hwx : weight x = 2 := by
      apply weight_two x a c (fun h => hca h.symm)
      · simp [x]
      · simp [x]
      · intro j hja hjc; simp only [x, decide_eq_false_iff_not]; rintro (h|h); exact hja h; exact hjc h
    have hwx' : weight x' = 1 := by
      apply weight_one x' c
      · simp [x']
      · intro j hj; simp only [x', decide_eq_false_iff_not]; exact hj
    have e1 := hcomp x; have e2 := hcomp x'
    rw [show threshold n 2 x = true from threshold_two_true x (by rw [hwx])] at e1
    rw [show threshold n 2 x' = false from threshold_two_false x' (by rw [hwx']; norm_num)] at e2
    rw [hbev] at e1
    rw [e2] at e1
    exact Bool.noConfusion e1
  · -- OR: x={a,b}, x'={b}, b true
    let x : Fin n → Bool := fun j => decide (j = a ∨ j = b)
    let x' : Fin n → Bool := fun j => decide (j = b)
    have hagree : ∀ j, j ≠ a → x j = x' j := by
      intro j hj; simp only [x, x']
      by_cases hjb : j = b
      · rw [hjb]; simp
      · have hja : ¬ (j = a ∨ j = b) := by rintro (h|h); exact hj h; exact hjb h
        rw [decide_eq_false_iff_not.mpr hja, decide_eq_false_iff_not.mpr hjb]
    have hg0eq : BCirc.evW C x (n + 0) = BCirc.evW C x' (n + 0) := by
      rw [g0val x, g0val x', hop2]
      simp [x, x']
    have hbev := beval_indep_of_single C hC hout hpos hpriv x x' hagree hg0eq
    have hwx : weight x = 2 := by
      apply weight_two x a b hab
      · simp [x]
      · simp [x]
      · intro j hja hjb; simp only [x, decide_eq_false_iff_not]; rintro (h|h); exact hja h; exact hjb h
    have hwx' : weight x' = 1 := by
      apply weight_one x' b
      · simp [x']
      · intro j hj; simp only [x', decide_eq_false_iff_not]; exact hj
    have e1 := hcomp x; have e2 := hcomp x'
    rw [show threshold n 2 x = true from threshold_two_true x (by rw [hwx])] at e1
    rw [show threshold n 2 x' = false from threshold_two_false x' (by rw [hwx']; norm_num)] at e2
    rw [hbev] at e1
    rw [e2] at e1
    exact Bool.noConfusion e1


theorem and_reach_badOr {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    (hpos : 0 < C.gates.length) {a b : Fin n} (hab : a ≠ b)
    (ha : (C.gates.get ⟨0, hpos⟩).2.1 = a.1) (hb : (C.gates.get ⟨0, hpos⟩).2.2 = b.1)
    (hand : (C.gates.get ⟨0, hpos⟩).1 = GateOp.and)
    (hreach : InCone C (n + 0) C.out) :
    ∃ H : Fin C.gates.length, isBadOr C a (C.gates.get H) = true ∧ H.val ≠ 0 := by
  have hdead : DeadAt C a (n + 0) := by
    unfold DeadAt; rw [BCirc.evW_gate C hC (uPt a) 0 hpos, hand, ha]
    rw [RSt.evW_input C a.2]; simp [uPt]
  have hlive : ¬ DeadAt C a C.out := by unfold DeadAt; rw [out_live C hn hcomp a]; simp
  obtain ⟨H, hbad, hge⟩ := exists_badOr_ge C hC a hdead hreach hlive
  refine ⟨H, hbad, ?_⟩
  -- n + 0 <= n + H.val, so H.val >= 0 trivially. Need !=0: if H.val=0, then H reads a wire <= ... 
  -- H's dead-arg is >= n+0? not nec. But H != 0: suppose H.val=0, then gate0 is bad-or, but it's AND.
  intro hv0
  -- H.val = 0 => H = gate0, so isBadOr a (gates[0]) true, but isBadOr requires gate is OR; gate0 is AND.
  unfold isBadOr at hbad
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
  obtain ⟨horH, _⟩ := hbad
  have hHeq : H = ⟨0, hpos⟩ := Fin.ext (by rw [hv0])
  rw [hHeq] at horH
  rw [hand] at horH
  exact absurd horH (by decide)


theorem Kval_one_unique {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) (i : Fin n)
    (h1 : Kval C i = 1) :
    ∃ H : GateOp × ℕ × ℕ, H ∈ C.gates ∧ H.1 = GateOp.or ∧
      i ∈ (Dset C H.2.1 ∪ Dset C H.2.2) ∧
      ∀ G ∈ C.gates, G.1 = GateOp.or → i ∈ (Dset C G.2.1 ∪ Dset C G.2.2) → G = H := by
  set p : GateOp × ℕ × ℕ → Bool := fun g => decide (g.1 = GateOp.or) &&
      (decide (i ∈ Dset C g.2.1) || decide (i ∈ Dset C g.2.2)) with hp
  have h1' : (C.gates.filter p).length = 1 := by rw [← Kval_eq_count2 C hC hn i]; exact h1
  obtain ⟨H, hH⟩ := List.length_eq_one_iff.mp h1'
  have hmem : H ∈ C.gates.filter p := by rw [hH]; simp
  rw [List.mem_filter] at hmem
  obtain ⟨hHg, hHpred⟩ := hmem
  -- decode p H = true
  have hHor : H.1 = GateOp.or := by
    by_contra hc; simp [p, hc] at hHpred
  have hHcov : i ∈ (Dset C H.2.1 ∪ Dset C H.2.2) := by
    rw [Finset.mem_union]
    simp only [p, hHor, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hHpred
    rcases hHpred with h | h
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨H, hHg, hHor, hHcov, ?_⟩
  intro G hG hGor hGcov
  have hGl : G ∈ C.gates.filter p := by
    rw [List.mem_filter]
    refine ⟨hG, ?_⟩
    simp only [p, hGor, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    rcases Finset.mem_union.mp hGcov with h | h
    · exact Or.inl h
    · exact Or.inr h
  rw [hH] at hGl
  simpa using hGl



theorem comb_or_gate0 {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) (hpos : 0 < C.gates.length)
    {a b : Fin n} (hab : a ≠ b)
    (hor : (C.gates.get ⟨0, hpos⟩).1 = GateOp.or)
    (ha : (C.gates.get ⟨0, hpos⟩).2.1 = a.1) (hb : (C.gates.get ⟨0, hpos⟩).2.2 = b.1) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  obtain ⟨h, hh, hne0, hreads, hcone⟩ := exists_incone_reader_of_gate0 C hC hn hcomp hpos hab ha hb
  exact ⟨a, or_gate0_arg_kval_two C hC hn hcomp hpos hab hor ha hb hh hne0 hreads hcone⟩


/-! ### Generalisation to the least *useful* gate (Wegener's `G`) -/

/-- A gate index is *useful* when its output wire reaches the circuit output. -/
def Useful (C : BCirc n) (g : ℕ) : Prop := InCone C (n + g) C.out


/-- If input `i` reaches wire `w` and `w < n`, then `w = i` (gate wires are `≥ n`). -/
theorem incone_input_eq {n : ℕ} {C : BCirc n} {i w : ℕ} (h : InCone C i w) (hw : w < n) :
    w = i := by
  induction h with
  | input => rfl
  | arg1 _ _ _ => omega
  | arg2 _ _ _ => omega


/-- A useful gate always exists (the output gate is useful). -/
theorem exists_useful {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) :
    ∃ g : Fin C.gates.length, Useful C g.val := by
  have hout : n ≤ C.out := out_ge_n C hn hcomp
  set G := C.out - n with hG
  have hGl : G < C.gates.length := by have := hC.2; omega
  refine ⟨⟨G, hGl⟩, ?_⟩
  unfold Useful
  have heq : C.out = n + G := by omega
  rw [heq]; exact InCone.input (n + G)

/-- If gate `g` (useful) reads wire `w`, then `w` reaches the output. -/
theorem useful_arg_reach {n : ℕ} (C : BCirc n) {g w : ℕ}
    (hgl : g < C.gates.length)
    (hread : (C.gates.get ⟨g, hgl⟩).2.1 = w ∨ (C.gates.get ⟨g, hgl⟩).2.2 = w)
    (hu : Useful C g) : InCone C w C.out := by
  unfold Useful at hu
  rcases hread with h | h
  · subst h; exact InCone.trans1 (InCone.arg1 hgl (InCone.input _)) hu
  · subst h; exact InCone.trans1 (InCone.arg2 hgl (InCone.input _)) hu

/-- If gate `g` is useful and reads a gate wire `n+k`, then `k` is useful and `k < g`. -/
theorem useful_of_arg_gate {n : ℕ} (C : BCirc n) (hC : C.WF) {g k : ℕ}
    (hgl : g < C.gates.length)
    (hread : (C.gates.get ⟨g, hgl⟩).2.1 = n + k ∨ (C.gates.get ⟨g, hgl⟩).2.2 = n + k)
    (hu : Useful C g) : Useful C k ∧ k < g := by
  have hklt : k < g := by
    rcases hread with h | h
    · have := (hC.1 g hgl).1; omega
    · have := (hC.1 g hgl).2; omega
  exact ⟨useful_arg_reach C hgl hread hu, hklt⟩

/-- The least useful gate reads only inputs: both its arguments are `< n`. -/
theorem least_useful_args_inputs {n : ℕ} (C : BCirc n) (hC : C.WF) {g : ℕ}
    (hgl : g < C.gates.length)
    (hleast : ∀ k, k < g → ¬ Useful C k)
    (hu : Useful C g) :
    (C.gates.get ⟨g, hgl⟩).2.1 < n ∧ (C.gates.get ⟨g, hgl⟩).2.2 < n := by
  constructor
  · by_contra h; push_neg at h
    set k := (C.gates.get ⟨g, hgl⟩).2.1 - n with hk
    have heq : (C.gates.get ⟨g, hgl⟩).2.1 = n + k := by omega
    have hkg : k < g := by have := (hC.1 g hgl).1; omega
    exact hleast k hkg (useful_of_arg_gate C hC hgl (Or.inl heq) hu).1
  · by_contra h; push_neg at h
    set k := (C.gates.get ⟨g, hgl⟩).2.2 - n with hk
    have heq : (C.gates.get ⟨g, hgl⟩).2.2 = n + k := by omega
    have hkg : k < g := by have := (hC.1 g hgl).2; omega
    exact hleast k hkg (useful_of_arg_gate C hC hgl (Or.inr heq) hu).1

/-- Generalised `second_badOr`: an in-cone reader `h` of `a` with `g0 < h` gives a bad-OR `H` for `a`
with `H.val ≠ g0`. -/
theorem second_badOrG {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {a : Fin n} {h : ℕ} (hh : h < C.gates.length) {g0 : ℕ} (hgh : g0 < h)
    (hreads : (C.gates.get ⟨h, hh⟩).2.1 = a.1 ∨ (C.gates.get ⟨h, hh⟩).2.2 = a.1)
    (hcone : InCone C (n + h) C.out) :
    ∃ H : Fin C.gates.length, isBadOr C a (C.gates.get H) = true ∧ H.val ≠ g0 := by
  have hout : n ≤ C.out := out_ge_n C hn hcomp
  rcases horh : (C.gates.get ⟨h, hh⟩).1 with _ | _
  · have hdead : DeadAt C a (n + h) := by
      unfold DeadAt; rw [BCirc.evW_gate C hC (uPt a) h hh, horh]
      rcases hreads with hh1 | hh2
      · rw [hh1, RSt.evW_input C a.2]; simp [uPt]
      · rw [hh2, RSt.evW_input C a.2]; simp [uPt]
    have hlive : ¬ DeadAt C a C.out := by unfold DeadAt; rw [out_live C hn hcomp a]; simp
    obtain ⟨H, hbad, hge⟩ := exists_badOr_ge C hC a hdead hcone hlive
    refine ⟨H, hbad, ?_⟩
    have hv : h ≤ H.val := by
      have := hge; simp only [Nat.add_le_add_iff_left] at this; exact this
    omega
  · have hbad : isBadOr C a (C.gates.get ⟨h, hh⟩) = true := by
      unfold isBadOr; rw [horh]; simp only [decide_true, Bool.true_and]
      rcases hreads with hh1 | hh2
      · rw [Bool.or_eq_true]; left; rw [hh1, RSt.evW_input C a.2]; simp [uPt]
      · rw [Bool.or_eq_true]; right; rw [hh2, RSt.evW_input C a.2]; simp [uPt]
    exact ⟨⟨h, hh⟩, hbad, by exact Ne.symm (Nat.ne_of_lt hgh)⟩

/-- Generalised `or_gate_arg_kval_two`: an ∨-gate `g0` on distinct input args `a,b`, with an in-cone
reader `h > g0` of `a`, has `2 ≤ Kval C a`. -/
theorem or_gate_arg_kval_two {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {g0 : ℕ} (hg0 : g0 < C.gates.length)
    {a b : Fin n}
    (hor : (C.gates.get ⟨g0, hg0⟩).1 = GateOp.or)
    (ha : (C.gates.get ⟨g0, hg0⟩).2.1 = a.1) (hb : (C.gates.get ⟨g0, hg0⟩).2.2 = b.1)
    {h : ℕ} (hh : h < C.gates.length) (hgh : g0 < h)
    (hreads : (C.gates.get ⟨h, hh⟩).2.1 = a.1 ∨ (C.gates.get ⟨h, hh⟩).2.2 = a.1)
    (hcone : InCone C (n + h) C.out) :
    2 ≤ Kval C a := by
  have hbad0 : isBadOr C a (C.gates.get ⟨g0, hg0⟩) = true := by
    unfold isBadOr; rw [hor]; simp only [decide_true, Bool.true_and]
    rw [Bool.or_eq_true]; left; rw [ha, RSt.evW_input C a.2]; simp [uPt]
  obtain ⟨H, hbadH, hHne⟩ := second_badOrG C hC hn hcomp hh hgh hreads hcone
  exact Kval_ge_two_of_two_pos C hC (by omega) a hg0 H.isLt (Ne.symm hHne) hbad0 hbadH


/-- Generalised reader existence at the least useful gate.
If `g` is the least useful gate and reads inputs `a, b` (distinct), then `a` has an in-cone reader
`h` with `g < h`. -/
theorem exists_incone_reader_of_useful {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {g : ℕ} (hg : g < C.gates.length)
    (hleast : ∀ k, k < g → ¬ Useful C k)
    {a b : Fin n} (hab : a ≠ b)
    (ha : (C.gates.get ⟨g, hg⟩).2.1 = a.1) (hb : (C.gates.get ⟨g, hg⟩).2.2 = b.1) :
    ∃ (h : ℕ) (hh : h < C.gates.length), g < h ∧
      ((C.gates.get ⟨h, hh⟩).2.1 = a.1 ∨ (C.gates.get ⟨h, hh⟩).2.2 = a.1) ∧
      InCone C (n + h) C.out := by
  by_contra hcon
  have hpriv : ∀ (k : ℕ) (hk : k < C.gates.length),
      ((C.gates.get ⟨k, hk⟩).2.1 = a.1 ∨ (C.gates.get ⟨k, hk⟩).2.2 = a.1) →
      k ≠ g → ¬ InCone C (n + k) C.out := by
    intro k hk hr hkg hc
    rcases Nat.lt_or_ge k g with hlt | hge
    · exact hleast k hlt hc
    · exact hcon ⟨k, hk, lt_of_le_of_ne hge (Ne.symm hkg), hr, hc⟩
  have hout : n ≤ C.out := out_ge_n C hn hcomp
  obtain ⟨c, hca, hcb⟩ := exists_third hn hab
  set op := (C.gates.get ⟨g, hg⟩).1 with hop
  have g0val : ∀ (x : Fin n → Bool), BCirc.evW C x (n + g) = gapp op (x a) (x b) := by
    intro x
    rw [BCirc.evW_gate C hC x g hg, ha, hb]
    congr 1
    · rw [RSt.evW_input C a.2]
    · rw [RSt.evW_input C b.2]
  rcases hop2 : op with _ | _
  · -- AND case: x={a,c}, x'={c}, b false both
    let x : Fin n → Bool := fun j => decide (j = a ∨ j = c)
    let x' : Fin n → Bool := fun j => decide (j = c)
    have hagree : ∀ j, j ≠ a → x j = x' j := by
      intro j hj; simp only [x, x']
      by_cases hjc : j = c
      · rw [hjc]; simp
      · have hja : ¬ (j = a ∨ j = c) := by rintro (h|h); exact hj h; exact hjc h
        rw [decide_eq_false_iff_not.mpr hja, decide_eq_false_iff_not.mpr hjc]
    have hg0eq : BCirc.evW C x (n + g) = BCirc.evW C x' (n + g) := by
      rw [g0val x, g0val x', hop2]
      have hxb : x b = false := by simp only [x, decide_eq_false_iff_not]; rintro (h|h); exact hab h.symm; exact hcb h.symm
      have hxb' : x' b = false := by simp only [x', decide_eq_false_iff_not]; exact (fun h => hcb h.symm)
      rw [hxb, hxb']; simp
    have hbev := beval_indep_of_single C hC hout hg hpriv x x' hagree hg0eq
    have hwx : weight x = 2 := by
      apply weight_two x a c (fun h => hca h.symm)
      · simp [x]
      · simp [x]
      · intro j hja hjc; simp only [x, decide_eq_false_iff_not]; rintro (h|h); exact hja h; exact hjc h
    have hwx' : weight x' = 1 := by
      apply weight_one x' c
      · simp [x']
      · intro j hj; simp only [x', decide_eq_false_iff_not]; exact hj
    have e1 := hcomp x; have e2 := hcomp x'
    rw [show threshold n 2 x = true from threshold_two_true x (by rw [hwx])] at e1
    rw [show threshold n 2 x' = false from threshold_two_false x' (by rw [hwx']; norm_num)] at e2
    rw [hbev] at e1
    rw [e2] at e1
    exact Bool.noConfusion e1
  · -- OR case: x={a,b}, x'={b}, b true both
    let x : Fin n → Bool := fun j => decide (j = a ∨ j = b)
    let x' : Fin n → Bool := fun j => decide (j = b)
    have hagree : ∀ j, j ≠ a → x j = x' j := by
      intro j hj; simp only [x, x']
      by_cases hjb : j = b
      · rw [hjb]; simp
      · have hja : ¬ (j = a ∨ j = b) := by rintro (h|h); exact hj h; exact hjb h
        rw [decide_eq_false_iff_not.mpr hja, decide_eq_false_iff_not.mpr hjb]
    have hg0eq : BCirc.evW C x (n + g) = BCirc.evW C x' (n + g) := by
      rw [g0val x, g0val x', hop2]
      simp [x, x']
    have hbev := beval_indep_of_single C hC hout hg hpriv x x' hagree hg0eq
    have hwx : weight x = 2 := by
      apply weight_two x a b hab
      · simp [x]
      · simp [x]
      · intro j hja hjb; simp only [x, decide_eq_false_iff_not]; rintro (h|h); exact hja h; exact hjb h
    have hwx' : weight x' = 1 := by
      apply weight_one x' b
      · simp [x']
      · intro j hj; simp only [x', decide_eq_false_iff_not]; exact hj
    have e1 := hcomp x; have e2 := hcomp x'
    rw [show threshold n 2 x = true from threshold_two_true x (by rw [hwx])] at e1
    rw [show threshold n 2 x' = false from threshold_two_false x' (by rw [hwx']; norm_num)] at e2
    rw [hbev] at e1
    rw [e2] at e1
    exact Bool.noConfusion e1

/-- **OR case at the least useful gate:** `∃ i, 2 ≤ Kval C i` when the least useful gate `g` is an
∨-gate reading distinct inputs `a, b`. -/
theorem comb_or_useful {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {g : ℕ} (hg : g < C.gates.length)
    (hleast : ∀ k, k < g → ¬ Useful C k)
    {a b : Fin n} (hab : a ≠ b)
    (hor : (C.gates.get ⟨g, hg⟩).1 = GateOp.or)
    (ha : (C.gates.get ⟨g, hg⟩).2.1 = a.1) (hb : (C.gates.get ⟨g, hg⟩).2.2 = b.1) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  obtain ⟨h, hh, hgh, hreads, hcone⟩ := exists_incone_reader_of_useful C hC hn hcomp hg hleast hab ha hb
  exact ⟨a, or_gate_arg_kval_two C hC hn hcomp hg hor ha hb hh hgh hreads hcone⟩


/-! ### Cut independence (the engine behind Wegener's `I,J` argument)

`beval_indep_of_cut` generalises `beval_indep_of_single`.  Rather than requiring that `a` feeds no
useful gate other than `g0`, it lets `a` feed *any* gates, as long as every gate downstream of a
*witness wire* `w0` only ever sees arguments that are themselves downstream of `w0` **unless** they
are not descendants of `a` at all.  If two points agree off `a` and at `w0`, then they agree at the
output.  The intended use is `w0 = n + H`, the output wire of the unique frontier `∨`-gate `H`. -/

theorem beval_indep_of_cut {n : ℕ} (C : BCirc n) (hC : C.WF)
    {a : Fin n} {w0 : ℕ} (hw0g : n ≤ w0)
    (hw0out : InCone C w0 C.out)
    (hcut : ∀ (k : ℕ) (hk : k < C.gates.length), InCone C w0 (n + k) →
        (InCone C w0 (C.gates.get ⟨k, hk⟩).2.1 ∨ ¬ InCone C a.1 (C.gates.get ⟨k, hk⟩).2.1) ∧
        (InCone C w0 (C.gates.get ⟨k, hk⟩).2.2 ∨ ¬ InCone C a.1 (C.gates.get ⟨k, hk⟩).2.2))
    (x x' : Fin n → Bool) (hagree : ∀ j, j ≠ a → x j = x' j)
    (hw0eq : BCirc.evW C x w0 = BCirc.evW C x' w0) :
    BCirc.beval C x = BCirc.beval C x' := by
  have key : ∀ w, w < n + C.gates.length → InCone C w C.out →
      (InCone C w0 w ∨ ¬ InCone C a.1 w) → BCirc.evW C x w = BCirc.evW C x' w := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hwlen hwout hcase
      by_cases hwn : w < n
      · rw [RSt.evW_input C hwn, RSt.evW_input C hwn]
        apply hagree
        intro heq
        have hw : w = a.1 := congrArg Fin.val heq
        rcases hcase with hc | hna
        · have hwa : w = w0 := incone_input_eq hc hwn
          omega
        · exact hna (hw.symm ▸ InCone.input a.1)
      · push_neg at hwn
        set g := w - n with hgdef
        have hgn : w = n + g := by omega
        have hg : g < C.gates.length := by omega
        rw [hgn, BCirc.evW_gate C hC x g hg, BCirc.evW_gate C hC x' g hg]
        congr 1
        · have hlt : (C.gates.get ⟨g, hg⟩).2.1 < w := by rw [hgn]; exact (hC.1 g hg).1
          have hlen : (C.gates.get ⟨g, hg⟩).2.1 < n + C.gates.length := by
            have := (hC.1 g hg).1; omega
          have hout' : InCone C (C.gates.get ⟨g, hg⟩).2.1 C.out := by
            rw [hgn] at hwout
            exact InCone.trans1 (InCone.arg1 hg (InCone.input _)) hwout
          have hcase' : InCone C w0 (C.gates.get ⟨g, hg⟩).2.1 ∨
              ¬ InCone C a.1 (C.gates.get ⟨g, hg⟩).2.1 := by
            rcases hcase with hc | hna
            · exact (hcut g hg (hgn ▸ hc)).1
            · right
              intro hca
              exact hna (by rw [hgn]; exact InCone.trans1 hca (InCone.arg1 hg (InCone.input _)))
          exact ih _ hlt hlen hout' hcase'
        · have hlt : (C.gates.get ⟨g, hg⟩).2.2 < w := by rw [hgn]; exact (hC.1 g hg).2
          have hlen : (C.gates.get ⟨g, hg⟩).2.2 < n + C.gates.length := by
            have := (hC.1 g hg).2; omega
          have hout' : InCone C (C.gates.get ⟨g, hg⟩).2.2 C.out := by
            rw [hgn] at hwout
            exact InCone.trans1 (InCone.arg2 hg (InCone.input _)) hwout
          have hcase' : InCone C w0 (C.gates.get ⟨g, hg⟩).2.2 ∨
              ¬ InCone C a.1 (C.gates.get ⟨g, hg⟩).2.2 := by
            rcases hcase with hc | hna
            · exact (hcut g hg (hgn ▸ hc)).2
            · right
              intro hca
              exact hna (by rw [hgn]; exact InCone.trans1 hca (InCone.arg2 hg (InCone.input _)))
          exact ih _ hlt hlen hout' hcase'
  exact key C.out hC.2 (InCone.input _) (Or.inl hw0out)

theorem succ_gate {C : BCirc n} {v t : ℕ} (h : InCone C v t) (hne : v ≠ t) :
    ∃ g : ℕ, ∃ hg : g < C.gates.length,
      ((C.gates.get ⟨g, hg⟩).2.1 = v ∨ (C.gates.get ⟨g, hg⟩).2.2 = v) ∧
      InCone C (n + g) t := by
  induction h with
  | input => exact absurd rfl hne
  | @arg1 g hg hrec ih =>
    by_cases hveq : (C.gates.get ⟨g, hg⟩).2.1 = v
    · exact ⟨g, hg, Or.inl hveq, InCone.input _⟩
    · obtain ⟨g', hg', harg', hreach⟩ := ih (by rintro rfl; exact hveq rfl)
      exact ⟨g', hg', harg', InCone.arg1 hg hreach⟩
  | @arg2 g hg hrec ih =>
    by_cases hveq : (C.gates.get ⟨g, hg⟩).2.2 = v
    · exact ⟨g, hg, Or.inr hveq, InCone.input _⟩
    · obtain ⟨g', hg', harg', hreach⟩ := ih (by rintro rfl; exact hveq rfl)
      exact ⟨g', hg', harg', InCone.arg2 hg hreach⟩

theorem exists_or_covers_both {n : ℕ} (C : BCirc n) (hC : C.WF) {a b : Fin n} {w : ℕ}
    (hwa : a ∈ Dset C w) (hwb : b ∈ Dset C w)
    (hreach : InCone C w C.out) (hout : a ∉ Dset C C.out) :
    ∃ G : Fin C.gates.length, (C.gates.get G).1 = GateOp.or ∧
      a ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2) ∧
      b ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2) := by
  have main : ∀ d, ∀ v, C.out - v = d → InCone C v C.out →
      a ∈ Dset C v → b ∈ Dset C v →
      ∃ G : Fin C.gates.length, (C.gates.get G).1 = GateOp.or ∧
        a ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2) ∧
        b ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro v hv hreach ha hb
      by_cases hvo : v = C.out
      · subst hvo; exact absurd ha hout
      · obtain ⟨g, hg, hreads, hreach'⟩ := succ_gate hreach hvo
        have hdle : n + g ≤ C.out := InCone.le hC hreach'
        have hubble : v < n + g := by
          rcases hreads with h | h <;> rw [← h]
          · exact (hC.1 g hg).1
          · exact (hC.1 g hg).2
        rcases hor : (C.gates.get ⟨g, hg⟩).1 with _ | _
        · -- AND gate
          have ha' : a ∈ Dset C (n + g) := by
            rw [Dset_gate_and C hC hg hor a]
            rcases hreads with h | h
            · exact Or.inl (h ▸ ha)
            · exact Or.inr (h ▸ ha)
          have hb' : b ∈ Dset C (n + g) := by
            rw [Dset_gate_and C hC hg hor b]
            rcases hreads with h | h
            · exact Or.inl (h ▸ hb)
            · exact Or.inr (h ▸ hb)
          exact ih (C.out - (n + g)) (by omega) (n + g) rfl hreach' ha' hb'
        · -- OR gate: covers both a and b
          refine ⟨⟨g, hg⟩, hor, ?_, ?_⟩
          · rw [Finset.mem_union]; rcases hreads with h | h
            · exact Or.inl (h ▸ ha)
            · exact Or.inr (h ▸ ha)
          · rw [Finset.mem_union]; rcases hreads with h | h
            · exact Or.inl (h ▸ hb)
            · exact Or.inr (h ▸ hb)
  exact main (C.out - w) w rfl hreach hwa hwb


/-- **Strengthened both-dead frontier with usefulness.**  Same as `exists_or_covers_both`, but the
covering `∨`-gate `G` is additionally *useful* (its output wire reaches `C.out`).  This is exactly
what `kval_two_of_frontier_dead` needs, so that `G`'s deadness at `a` can be upgraded to a second
bad-`∨` downstream. -/
theorem exists_or_covers_both_useful {n : ℕ} (C : BCirc n) (hC : C.WF) {a b : Fin n} {w : ℕ}
    (hwa : a ∈ Dset C w) (hwb : b ∈ Dset C w)
    (hreach : InCone C w C.out) (hout : a ∉ Dset C C.out) :
    ∃ G : Fin C.gates.length, (C.gates.get G).1 = GateOp.or ∧
      a ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2) ∧
      b ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2) ∧
      InCone C (n + G.val) C.out := by
  have main : ∀ d, ∀ v, C.out - v = d → InCone C v C.out →
      a ∈ Dset C v → b ∈ Dset C v →
      ∃ G : Fin C.gates.length, (C.gates.get G).1 = GateOp.or ∧
        a ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2) ∧
        b ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2) ∧
        InCone C (n + G.val) C.out := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro v hv hreach ha hb
      by_cases hvo : v = C.out
      · subst hvo; exact absurd ha hout
      · obtain ⟨g, hg, hreads, hreach'⟩ := succ_gate hreach hvo
        have hdle : n + g ≤ C.out := InCone.le hC hreach'
        have hubble : v < n + g := by
          rcases hreads with h | h <;> rw [← h]
          · exact (hC.1 g hg).1
          · exact (hC.1 g hg).2
        rcases hor : (C.gates.get ⟨g, hg⟩).1 with _ | _
        · have ha' : a ∈ Dset C (n + g) := by
            rw [Dset_gate_and C hC hg hor a]
            rcases hreads with h | h
            · exact Or.inl (h ▸ ha)
            · exact Or.inr (h ▸ ha)
          have hb' : b ∈ Dset C (n + g) := by
            rw [Dset_gate_and C hC hg hor b]
            rcases hreads with h | h
            · exact Or.inl (h ▸ hb)
            · exact Or.inr (h ▸ hb)
          exact ih (C.out - (n + g)) (by omega) (n + g) rfl hreach' ha' hb'
        · refine ⟨⟨g, hg⟩, hor, ?_, ?_, hreach'⟩
          · rw [Finset.mem_union]; rcases hreads with h | h
            · exact Or.inl (h ▸ ha)
            · exact Or.inr (h ▸ ha)
          · rw [Finset.mem_union]; rcases hreads with h | h
            · exact Or.inl (h ▸ hb)
            · exact Or.inr (h ▸ hb)
  exact main (C.out - w) w rfl hreach hwa hwb

theorem least_useful_and_or_covers_both {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {g : ℕ} (hg : g < C.gates.length)
    (hug : Useful C g)
    {a b : Fin n} (hab : a ≠ b)
    (hand : (C.gates.get ⟨g, hg⟩).1 = GateOp.and)
    (ha : (C.gates.get ⟨g, hg⟩).2.1 = a.1) (hb : (C.gates.get ⟨g, hg⟩).2.2 = b.1) :
    ∃ G : Fin C.gates.length, (C.gates.get G).1 = GateOp.or ∧
      a ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2) ∧
      b ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2) := by
  have hout : n ≤ C.out := out_ge_n C hn hcomp
  -- n+g is dead at u_a and u_b: D(n+g) = {a,b}
  have hDeq : Dset C (n + g) = {a, b} :=
    Dset_and_inputs C hC hg a b hand ha hb
  have hwa : a ∈ Dset C (n + g) := by rw [hDeq]; simp
  have hwb : b ∈ Dset C (n + g) := by rw [hDeq]; simp
  -- out is live at a
  have hlive : ¬ DeadAt C a C.out := by
    unfold DeadAt; rw [out_live C hn hcomp a]; simp
  have houta : a ∉ Dset C C.out := by
    rw [mem_Dset]; exact hlive
  exact exists_or_covers_both C hC hwa hwb hug houta

/-- **Least-useful `∧`-gate frontier `∨` covering both inputs, with usefulness.**  At the least useful
`∧`-gate on distinct inputs `a, b`, the both-dead frontier lemma yields a *useful* `∨`-gate whose
`D`-union covers both `a` and `b`.  This combines `least_useful_and_or_covers_both`'s coverage with
`exists_or_covers_both_useful`'s reachability, and is the object Wegener's `I,J` analysis runs on. -/
theorem least_useful_and_or_covers_both_useful {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {g : ℕ} (hg : g < C.gates.length)
    (hug : Useful C g)
    {a b : Fin n} (_hab : a ≠ b)
    (hand : (C.gates.get ⟨g, hg⟩).1 = GateOp.and)
    (ha : (C.gates.get ⟨g, hg⟩).2.1 = a.1) (hb : (C.gates.get ⟨g, hg⟩).2.2 = b.1) :
    ∃ G : Fin C.gates.length, (C.gates.get G).1 = GateOp.or ∧
      a ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2) ∧
      b ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2) ∧
      InCone C (n + G.val) C.out := by
  have hout : n ≤ C.out := out_ge_n C hn hcomp
  have hDeq : Dset C (n + g) = {a, b} := Dset_and_inputs C hC hg a b hand ha hb
  have hwa : a ∈ Dset C (n + g) := by rw [hDeq]; simp
  have hwb : b ∈ Dset C (n + g) := by rw [hDeq]; simp
  have hlive : ¬ DeadAt C a C.out := by
    unfold DeadAt; rw [out_live C hn hcomp a]; simp
  have houta : a ∉ Dset C C.out := by rw [mem_Dset]; exact hlive
  exact exists_or_covers_both_useful C hC hwa hwb hug houta

theorem exists_badOr_ge_live {n : ℕ} (C : BCirc n) (hC : C.WF) (i : Fin n) {w : ℕ}
    (hwd : DeadAt C i w) {v : ℕ} (hc : InCone C w v) (hv : ¬ DeadAt C i v) :
    ∃ g : Fin C.gates.length, isBadOr C i (C.gates.get g) = true ∧ w ≤ n + g.val ∧
      ¬ DeadAt C i (n + g.val) := by
  induction hc with
  | input => exact absurd hwd hv
  | @arg1 g hg h ih =>
    by_cases hdead : DeadAt C i (C.gates.get ⟨g, hg⟩).2.1
    · exact ⟨⟨g, hg⟩, gate_dead_arg_isBad C hC i hg hv (Or.inl hdead),
        Nat.le_trans (InCone.le hC h) (Nat.le_of_lt (hC.1 g hg).1), hv⟩
    · obtain ⟨gg, hbad, hge, hlive⟩ := ih hdead; exact ⟨gg, hbad, by omega, hlive⟩
  | @arg2 g hg h ih =>
    by_cases hdead : DeadAt C i (C.gates.get ⟨g, hg⟩).2.2
    · exact ⟨⟨g, hg⟩, gate_dead_arg_isBad C hC i hg hv (Or.inr hdead),
        Nat.le_trans (InCone.le hC h) (Nat.le_of_lt (hC.1 g hg).2), hv⟩
    · obtain ⟨gg, hbad, hge, hlive⟩ := ih hdead; exact ⟨gg, hbad, by omega, hlive⟩

/-- **Two bad-`∨` gates from a dead frontier `∨`-gate.**  Suppose `G` is a useful `∨`-gate,
`a` is dead at one of its arguments (so `G` is a bad-`∨` for `a`), and moreover `a` is dead at the
*output* wire of `G`.  Then the output `n+G` is a dead wire reaching the live output `C.out`, so a
second bad-`∨` for `a` exists strictly after `G`.  Two distinct bad-`∨` gates give `2 ≤ Kval C a`.

This is Wegener's sub-case "there are paths from `x_i` to **both** predecessors `I`, `J` of `H`"
(the `a ∈ D(I) ∩ D(J)` case): the frontier `∨`-gate `H = G` and the next `∨` on the way out both
count. -/
theorem kval_two_of_frontier_dead {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {a : Fin n} (G : Fin C.gates.length)
    (hor : (C.gates.get G).1 = GateOp.or)
    (hmem : a ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2))
    (hdeadG : DeadAt C a (n + G.val))
    (huseful : InCone C (n + G.val) C.out) :
    2 ≤ Kval C a := by
  have hbadG : isBadOr C a (C.gates.get G) = true := by
    rw [isBadOr_eq]
    simp only [hor, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    rcases Finset.mem_union.mp hmem with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hlive : ¬ DeadAt C a C.out := by unfold DeadAt; rw [out_live C hn hcomp a]; simp
  obtain ⟨H, hbadH, hge, hHlive⟩ := exists_badOr_ge_live C hC a hdeadG huseful hlive
  have hne : G.val ≠ H.val := by
    intro heq
    have hHG : H = G := Fin.ext heq.symm
    rw [hHG] at hHlive
    exact hHlive hdeadG
  exact Kval_ge_two_of_two_pos C hC (by omega) a G.isLt H.isLt hne hbadG hbadH


/-- **AND-cone reachability.**  `AndReach C x w` holds when `w` is reachable from wire `x` along a
path all of whose gates are `∧`-gates (the trivial path `x = w` always counts).  This is the
structural relation underlying Wegener's phrase “the first `∨`-gates on these paths”: an
`∧`-only path from an input carries the input's value unchanged, so it is dead exactly when the
input is dead. -/
inductive AndReach {n : ℕ} (C : BCirc n) : ℕ → ℕ → Prop where
  | refl (w : ℕ) : AndReach C w w
  | and1 {w g : ℕ} (hg : g < C.gates.length)
      (hand : (C.gates.get ⟨g, hg⟩).1 = GateOp.and)
      (h : AndReach C w (C.gates.get ⟨g, hg⟩).2.1) : AndReach C w (n + g)
  | and2 {w g : ℕ} (hg : g < C.gates.length)
      (hand : (C.gates.get ⟨g, hg⟩).1 = GateOp.and)
      (h : AndReach C w (C.gates.get ⟨g, hg⟩).2.2) : AndReach C w (n + g)

/-- **`AndReach` is transitive.**  If `w` is `∧`-reachable from `x` and `z` is `∧`-reachable
from `w`, then `z` is `∧`-reachable from `x`. -/
theorem AndReach.trans {n : ℕ} {C : BCirc n} {x y z : ℕ}
    (h1 : AndReach C x y) (h2 : AndReach C y z) : AndReach C x z := by
  induction h2 generalizing x with
  | refl => exact h1
  | and1 hg hand h' ih => exact AndReach.and1 hg hand (ih h1)
  | and2 hg hand h' ih => exact AndReach.and2 hg hand (ih h1)

/-- Along an `∧`-only path from input `a`, every wire is `false` at the top point `uPt a`
(where coordinate `a` is `false`): `∧` of `false` with anything is `false`. -/
theorem AndReach.dead_of_dead {n : ℕ} (C : BCirc n) (hC : C.WF) {a : Fin n} {x w : ℕ}
    (hdeadx : BCirc.evW C (uPt a) x = false)
    (h : AndReach C x w) : BCirc.evW C (uPt a) w = false := by
  induction h with
  | refl => exact hdeadx
  | and1 hg hand h' ih =>
    rw [BCirc.evW_gate C hC (uPt a) _ hg, hand, gapp_and]
    rw [ih]; simp
  | and2 hg hand h' ih =>
    rw [BCirc.evW_gate C hC (uPt a) _ hg, hand, gapp_and]
    rw [ih]; simp

/-- Along an `∧`-only path from input `a`, every wire is `false` at the top point `uPt a`. -/
theorem AndReach.dead {n : ℕ} (C : BCirc n) (hC : C.WF) {a : Fin n} {w : ℕ}
    (hw : w < n + C.gates.length) (h : AndReach C a.1 w) : BCirc.evW C (uPt a) w = false :=
  AndReach.dead_of_dead C hC (a := a) (by rw [RSt.evW_input C a.2]; simp [uPt]) h


/-- An `∨`-gate reading an `∧`-reachable wire of input `a` is a bad-`∨` for `a`: that argument is
`false` at `uPt a`.  This is exactly Wegener's “the first `∨`-gates on the paths from `x_i`”. -/
theorem andReach_or_isBadOr {n : ℕ} (C : BCirc n) (hC : C.WF) {a : Fin n}
    {g : ℕ} (hg : g < C.gates.length) (hor : (C.gates.get ⟨g, hg⟩).1 = GateOp.or)
    {w : ℕ} (hw : w < n + C.gates.length)
    (hr : (C.gates.get ⟨g, hg⟩).2.1 = w ∨ (C.gates.get ⟨g, hg⟩).2.2 = w)
    (hareach : AndReach C a.1 w) :
    isBadOr C a (C.gates.get ⟨g, hg⟩) = true := by
  have hdead : BCirc.evW C (uPt a) w = false := AndReach.dead C hC hw hareach
  rw [isBadOr_eq]
  simp only [hor, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, mem_Dset]
  rcases hr with h | h
  · exact Or.inl (by rw [h]; exact hdead)
  · exact Or.inr (by rw [h]; exact hdead)

/-- **Two `∨`-gates reading `∧`-reachable wires give `2 ≤ Kval`.**  If `g₁ ≠ g₂` are distinct
`∨`-gates each reading an `∧`-reachable wire of input `a`, then `2 ≤ Kval C a`.  This is the
counting core of Wegener's `I,J` dichotomy for the least useful `∧`-gate. -/
theorem Kval_two_of_andReach_pair {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) {a : Fin n}
    {g1 g2 : ℕ} (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length) (hne : g1 ≠ g2)
    (hor1 : (C.gates.get ⟨g1, hg1⟩).1 = GateOp.or)
    (hor2 : (C.gates.get ⟨g2, hg2⟩).1 = GateOp.or)
    {w1 : ℕ} (hw1 : w1 < n + C.gates.length)
    (hr1 : (C.gates.get ⟨g1, hg1⟩).2.1 = w1 ∨ (C.gates.get ⟨g1, hg1⟩).2.2 = w1)
    (ha1 : AndReach C a.1 w1)
    {w2 : ℕ} (hw2 : w2 < n + C.gates.length)
    (hr2 : (C.gates.get ⟨g2, hg2⟩).2.1 = w2 ∨ (C.gates.get ⟨g2, hg2⟩).2.2 = w2)
    (ha2 : AndReach C a.1 w2) :
    2 ≤ Kval C a :=
  Kval_ge_two_of_two_pos C hC hn a hg1 hg2 hne
    (andReach_or_isBadOr C hC hg1 hor1 hw1 hr1 ha1)
    (andReach_or_isBadOr C hC hg2 hor2 hw2 hr2 ha2)


/-- **Wegener's Case A (both predecessors `∧`-reachable).**  If `h` is a useful `∨`-gate and *both*
its arguments are `∧`-reachable from input `a`, then `2 ≤ Kval C a`: the output wire `n + h` is dead
at `u_a` (an `∨` of two `false` values), so `kval_two_of_frontier_dead` supplies a second bad-`∨`
downstream.  This is Wegener's “if there are paths from `x_i` to `I` and from `x_i` to `J`”
branch, where both predecessors of the unique first-`∨`-gate `H` are reached. -/
theorem caseA_two_of_andReach_both {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {a : Fin n} {h : ℕ} (hh : h < C.gates.length)
    (hor : (C.gates.get ⟨h, hh⟩).1 = GateOp.or)
    (hcone : InCone C (n + h) C.out)
    (hr1 : AndReach C a.1 (C.gates.get ⟨h, hh⟩).2.1)
    (hr2 : AndReach C a.1 (C.gates.get ⟨h, hh⟩).2.2) :
    2 ≤ Kval C a := by
  have hw1 : (C.gates.get ⟨h, hh⟩).2.1 < n + C.gates.length := by have := (hC.1 h hh).1; omega
  have hw2 : (C.gates.get ⟨h, hh⟩).2.2 < n + C.gates.length := by have := (hC.1 h hh).2; omega
  have hd1 : BCirc.evW C (uPt a) (C.gates.get ⟨h, hh⟩).2.1 = false := AndReach.dead C hC hw1 hr1
  have hd2 : BCirc.evW C (uPt a) (C.gates.get ⟨h, hh⟩).2.2 = false := AndReach.dead C hC hw2 hr2
  have hmem : a ∈ (Dset C (C.gates.get ⟨h, hh⟩).2.1 ∪ Dset C (C.gates.get ⟨h, hh⟩).2.2) := by
    rw [Finset.mem_union]; left; rw [mem_Dset]; exact hd1
  have hdeadh : DeadAt C a (n + h) := by
    unfold DeadAt
    rw [BCirc.evW_gate C hC (uPt a) h hh, hor, hd1, hd2]; rfl
  exact kval_two_of_frontier_dead C hC hn hcomp ⟨h, hh⟩ hor hmem hdeadh hcone


/-- **General Case A engine (both arguments dead).**  If `G` is a useful `∨`-gate and input `a` is
*dead at both* of its arguments, then `n + G` is dead at `a` (an `∨` of two `false`), and
`kval_two_of_frontier_dead` supplies a second bad-`∨` downstream, giving `2 ≤ Kval C a`.  This
generalises `caseA_two_of_andReach_both` (deadness from `∧`-reachability) to arbitrary `D`-set
membership of both arguments — the form needed when the frontier `∨`-gate's arguments are dead for a
reason other than `∧`-reachability. -/
theorem caseA_two_of_dead_both {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {a : Fin n} (G : Fin C.gates.length)
    (hor : (C.gates.get G).1 = GateOp.or)
    (hcone : InCone C (n + G.val) C.out)
    (hd1 : a ∈ Dset C (C.gates.get G).2.1)
    (hd2 : a ∈ Dset C (C.gates.get G).2.2) :
    2 ≤ Kval C a := by
  have he1 : BCirc.evW C (uPt a) (C.gates.get G).2.1 = false := (mem_Dset C _ a).mp hd1
  have he2 : BCirc.evW C (uPt a) (C.gates.get G).2.2 = false := (mem_Dset C _ a).mp hd2
  have hmem : a ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2) := by
    rw [Finset.mem_union]; exact Or.inl hd1
  have hdeadh : DeadAt C a (n + G.val) := by
    unfold DeadAt
    rw [BCirc.evW_gate C hC (uPt a) G.val G.isLt, hor, he1, he2]; rfl
  exact kval_two_of_frontier_dead C hC hn hcomp G hor hmem hdeadh hcone

/-- **Every path from an input to a live output meets a `∨`-gate.**  If all gates on *some* path
from `a` to the output were `∧`-gates, then that whole `∧`-only path from `a` would stay `false`
at `uPt a`, contradicting that the output is `true` there (`out_live`).  Concretely: there is no
`AndReach` path from `a` all the way to the output wire `C.out`. -/
theorem not_andReach_out {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) (a : Fin n) :
    ¬ AndReach C a.1 C.out := by
  intro h
  have hout : n ≤ C.out := out_ge_n C hn hcomp
  have hl : AndReach C a.1 C.out := h
  have hdead : BCirc.evW C (uPt a) C.out = false :=
    AndReach.dead_of_dead C hC (a := a) (by rw [RSt.evW_input C a.2]; simp [uPt]) hl
  rw [out_live C hn hcomp a] at hdead
  exact Bool.noConfusion hdead


/-- **Existence of a “first `∨`-gate” on an `∧`-only path.**  If `w` is `∧`-reachable from input
`a`, reaches the output, and the output is *not* `∧`-reachable from `a` (always true when the
circuit computes `T_n²`, by `not_andReach_out`), then there is an `∨`-gate reading an `∧`-reachable
wire of `a`.  This is Wegener's “each path from `x_i` to the output contains an `∨`-gate”.

Proof: walk forward from `w` following `succ_gate`.  At each `∧`-gate the output `n+g` is again
`∧`-reachable (via `AndReach.and1`/`and2`) and strictly larger; at the first `∨`-gate we stop.  The
walk terminates because every wire on the path is `≤ C.out < n + C.gates.length`. -/
theorem exists_first_or {n : ℕ} (C : BCirc n) (hC : C.WF) {a : Fin n} {w : ℕ}
    (hreach : InCone C w C.out) (hareach : AndReach C a.1 w)
    (hnoout : ¬ AndReach C a.1 C.out) :
    ∃ (g : ℕ) (hg : g < C.gates.length), (C.gates.get ⟨g, hg⟩).1 = GateOp.or ∧
      ∃ w', w' < n + C.gates.length ∧
        ((C.gates.get ⟨g, hg⟩).2.1 = w' ∨ (C.gates.get ⟨g, hg⟩).2.2 = w') ∧ AndReach C a.1 w' := by
  -- Strong induction on `C.out - w`.
  have main : ∀ d, ∀ w, C.out - w = d → InCone C w C.out → AndReach C a.1 w →
      ∃ (g : ℕ) (hg : g < C.gates.length), (C.gates.get ⟨g, hg⟩).1 = GateOp.or ∧
        ∃ w', w' < n + C.gates.length ∧
          ((C.gates.get ⟨g, hg⟩).2.1 = w' ∨ (C.gates.get ⟨g, hg⟩).2.2 = w') ∧ AndReach C a.1 w' := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro w _ hreach hareach
      by_cases hout : w = C.out
      · exact absurd (hout ▸ hareach) hnoout
      · obtain ⟨g, hg, hreads, hreach'⟩ := succ_gate hreach hout
        have hdle : n + g ≤ C.out := InCone.le hC hreach'
        have hgt : n + g > w := by
          rcases hreads with h | h <;> rw [← h]
          · exact (hC.1 g hg).1
          · exact (hC.1 g hg).2
        rcases hor : (C.gates.get ⟨g, hg⟩).1 with _ | _
        · -- AND: `n+g` is ∧-reachable, strictly larger; recurse.
          have har' : AndReach C a.1 (n + g) := by
            rcases hreads with h | h
            · exact AndReach.and1 hg hor (h ▸ hareach)
            · exact AndReach.and2 hg hor (h ▸ hareach)
          exact ih (C.out - (n + g)) (by omega) (n + g) rfl hreach' har'
        · -- OR: found it.  The gate reads `w` (∧-reachable) directly.
          refine ⟨g, hg, hor, ?_⟩
          rcases hreads with h | h
          · exact ⟨w, by have := (hC.1 g hg).1; omega, Or.inl h, hareach⟩
          · exact ⟨w, by have := (hC.1 g hg).2; omega, Or.inr h, hareach⟩
  exact main (C.out - w) w rfl hreach hareach


/-- **Two distinct `∨`-readers of the shared `∧`-cone wire `n + g0`.**  If `g0` is the `∧`-gate
reading inputs `a, b`, then `n + g0` is `∧`-reachable from both `a` and `b`.  Hence any `∨`-gate
reading `n + g0` is, by `andReach_or_isBadOr`, simultaneously a bad-`∨` for `a` *and* for `b`.
Two distinct such `∨`-gates therefore give `2 ≤ Kval C a` and `2 ≤ Kval C b`. -/
theorem Kval_two_of_shared_and_wire {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n)
    {g0 : ℕ} (hg0 : g0 < C.gates.length)
    (hand : (C.gates.get ⟨g0, hg0⟩).1 = GateOp.and)
    {a : Fin n} (ha : (C.gates.get ⟨g0, hg0⟩).2.1 = a.1)
    {g1 g2 : ℕ} (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length) (hne : g1 ≠ g2)
    (hor1 : (C.gates.get ⟨g1, hg1⟩).1 = GateOp.or)
    (hor2 : (C.gates.get ⟨g2, hg2⟩).1 = GateOp.or)
    (hr1 : (C.gates.get ⟨g1, hg1⟩).2.1 = n + g0 ∨ (C.gates.get ⟨g1, hg1⟩).2.2 = n + g0)
    (hr2 : (C.gates.get ⟨g2, hg2⟩).2.1 = n + g0 ∨ (C.gates.get ⟨g2, hg2⟩).2.2 = n + g0) :
    2 ≤ Kval C a :=
  Kval_two_of_andReach_pair C hC hn hg1 hg2 hne hor1 hor2
    (by have := (hC.1 g0 hg0).1; omega)
    hr1
    (AndReach.and1 hg0 hand (by rw [ha]; exact AndReach.refl a.1))
    (by have := (hC.1 g0 hg0).1; omega)
    hr2
    (AndReach.and1 hg0 hand (by rw [ha]; exact AndReach.refl a.1))

/-- From the least useful `∧`-gate on distinct inputs `a, b`, input `a` has a “first `∨`-gate”:
an `∨`-gate reading an `∧`-reachable wire of `a`, whose output still reaches the circuit output. -/
theorem exists_first_or_input {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    (a : Fin n) (hreach : InCone C a.1 C.out) :
    ∃ (g : ℕ) (hg : g < C.gates.length), (C.gates.get ⟨g, hg⟩).1 = GateOp.or ∧
      ∃ w', w' < n + C.gates.length ∧
        ((C.gates.get ⟨g, hg⟩).2.1 = w' ∨ (C.gates.get ⟨g, hg⟩).2.2 = w') ∧ AndReach C a.1 w' :=
  exists_first_or C hC hreach (AndReach.refl a.1) (not_andReach_out C hC hn hcomp a)


/-- **Reduction of `comb` to the first-`∨` count.**  If at the least useful gate — a `∧`-gate on
distinct inputs `a, b` — either input `a` has two distinct `∨`-gates reading its `∧`-cone, or `b`
does, then `comb` holds (`∃ i, 2 ≤ Kval C i`).  Both alternatives instantiate
`Kval_two_of_andReach_pair`; this lemma packages the final step so that only the purely structural
counting fact remains. -/
theorem comb_of_andReach_pair {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    {a b : Fin n}
    (hcase : (∃ g1 g2 : ℕ, ∃ hg1 : g1 < C.gates.length, ∃ hg2 : g2 < C.gates.length, g1 ≠ g2 ∧
        (C.gates.get ⟨g1, hg1⟩).1 = GateOp.or ∧ (C.gates.get ⟨g2, hg2⟩).1 = GateOp.or ∧
        (∃ w1, w1 < n + C.gates.length ∧
          ((C.gates.get ⟨g1, hg1⟩).2.1 = w1 ∨ (C.gates.get ⟨g1, hg1⟩).2.2 = w1) ∧ AndReach C a.1 w1) ∧
        (∃ w2, w2 < n + C.gates.length ∧
          ((C.gates.get ⟨g2, hg2⟩).2.1 = w2 ∨ (C.gates.get ⟨g2, hg2⟩).2.2 = w2) ∧ AndReach C a.1 w2))
      ∨ (∃ g1 g2 : ℕ, ∃ hg1 : g1 < C.gates.length, ∃ hg2 : g2 < C.gates.length, g1 ≠ g2 ∧
        (C.gates.get ⟨g1, hg1⟩).1 = GateOp.or ∧ (C.gates.get ⟨g2, hg2⟩).1 = GateOp.or ∧
        (∃ w1, w1 < n + C.gates.length ∧
          ((C.gates.get ⟨g1, hg1⟩).2.1 = w1 ∨ (C.gates.get ⟨g1, hg1⟩).2.2 = w1) ∧ AndReach C b.1 w1) ∧
        (∃ w2, w2 < n + C.gates.length ∧
          ((C.gates.get ⟨g2, hg2⟩).2.1 = w2 ∨ (C.gates.get ⟨g2, hg2⟩).2.2 = w2) ∧ AndReach C b.1 w2))) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  rcases hcase with
    ⟨g1, g2, hg1, hg2, hne, hor1, hor2, ⟨w1, hw1, hr1, ha1⟩, ⟨w2, hw2, hr2, ha2⟩⟩ |
    ⟨g1, g2, hg1, hg2, hne, hor1, hor2, ⟨w1, hw1, hr1, ha1⟩, ⟨w2, hw2, hr2, ha2⟩⟩
  · exact ⟨a, Kval_two_of_andReach_pair C hC (by omega) hg1 hg2 hne hor1 hor2 hw1 hr1 ha1 hw2 hr2 ha2⟩
  · exact ⟨b, Kval_two_of_andReach_pair C hC (by omega) hg1 hg2 hne hor1 hor2 hw1 hr1 ha1 hw2 hr2 ha2⟩


/-- **Gate-`0` `∧` case with two `∨`-readers of its output.**  If the first gate is an `∧`-gate
reading distinct inputs `a, b`, and two distinct `∨`-gates both read wire `n + 0`, then `comb`
holds (`2 ≤ Kval C a`).  This is the clean sub-case of the `∧`-case at the first gate (the output
wire `n + 0` lies in the `∧`-cone of both `a` and `b`, so each such `∨`-reader is a bad-`∨` for
`a`). -/
theorem comb_and_gate0_two_orreaders {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hpos : 0 < C.gates.length)
    {a b : Fin n} (hab : a ≠ b)
    (hand : (C.gates.get ⟨0, hpos⟩).1 = GateOp.and)
    (ha : (C.gates.get ⟨0, hpos⟩).2.1 = a.1) (hb : (C.gates.get ⟨0, hpos⟩).2.2 = b.1)
    {g1 g2 : ℕ} (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length) (hne : g1 ≠ g2)
    (hor1 : (C.gates.get ⟨g1, hg1⟩).1 = GateOp.or)
    (hor2 : (C.gates.get ⟨g2, hg2⟩).1 = GateOp.or)
    (hr1 : (C.gates.get ⟨g1, hg1⟩).2.1 = n + 0 ∨ (C.gates.get ⟨g1, hg1⟩).2.2 = n + 0)
    (hr2 : (C.gates.get ⟨g2, hg2⟩).2.1 = n + 0 ∨ (C.gates.get ⟨g2, hg2⟩).2.2 = n + 0) :
    ∃ i : Fin n, 2 ≤ Kval C i :=
  ⟨a, Kval_two_of_shared_and_wire C hC (by omega) hpos hand ha hg1 hg2 hne hor1 hor2 hr1 hr2⟩


/-- **Direct `∨` reader + `∨` reader of a dead wire ⇒ `Kval ≥ 2`.**  If `g1` is a `∨`-gate reading
input `a` directly (always a bad-`∨` for `a`) and `g2 ≠ g1` is a `∨`-gate reading any wire `u` that
is dead at `a` (`a ∈ Dset C u`), then `2 ≤ Kval C a`: both `g1` and `g2` are bad-`∨` gates.  This
packages the "two distinct bad-`∨` gates" count behind a concrete pair of readers and generalises
`Kval_two_of_shared_and_wire` away from the specific shared wire `n + g0`. -/
theorem Kval_two_of_direct_and_dead {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) {a : Fin n}
    {g1 g2 : ℕ} (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length) (hne : g1 ≠ g2)
    (hor1 : (C.gates.get ⟨g1, hg1⟩).1 = GateOp.or)
    (hor2 : (C.gates.get ⟨g2, hg2⟩).1 = GateOp.or)
    (hrA : (C.gates.get ⟨g1, hg1⟩).2.1 = a.1 ∨ (C.gates.get ⟨g1, hg1⟩).2.2 = a.1)
    {u : ℕ} (hu : (C.gates.get ⟨g2, hg2⟩).2.1 = u ∨ (C.gates.get ⟨g2, hg2⟩).2.2 = u)
    (hdead : a ∈ Dset C u) :
    2 ≤ Kval C a := by
  have hbad1 : isBadOr C a (C.gates.get ⟨g1, hg1⟩) = true := by
    rw [isBadOr_eq]; simp only [hor1, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    rcases hrA with h | h
    · left; rw [h, Dset_input_eq_singleton]; simp
    · right; rw [h, Dset_input_eq_singleton]; simp
  have hbad2 : isBadOr C a (C.gates.get ⟨g2, hg2⟩) = true := by
    rw [isBadOr_eq]; simp only [hor2, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    rcases hu with h | h
    · left; rw [h]; exact hdead
    · right; rw [h]; exact hdead
  exact Kval_ge_two_of_two_pos C hC hn a hg1 hg2 hne hbad1 hbad2

/-- **`∧`-gate, direct `∨` reader + reader of the shared wire ⇒ `Kval ≥ 2`.**  General-position
counterpart of `comb_and_gate0_two_orreaders`: for an `∧`-gate `g0` on distinct inputs `a, b`
(whose output wire `n + g0` has `D`-set `{a, b}`), a `∨`-gate reading input `a` directly together
with a distinct `∨`-gate reading `n + g0` gives `2 ≤ Kval C a`. -/
theorem and_gate_orreader_shared_wire {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n)
    {g0 : ℕ} (hg0 : g0 < C.gates.length)
    {a b : Fin n} (_hab : a ≠ b)
    (hand : (C.gates.get ⟨g0, hg0⟩).1 = GateOp.and)
    (ha : (C.gates.get ⟨g0, hg0⟩).2.1 = a.1) (hb : (C.gates.get ⟨g0, hg0⟩).2.2 = b.1)
    {g1 g2 : ℕ} (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length) (hne : g1 ≠ g2)
    (hor1 : (C.gates.get ⟨g1, hg1⟩).1 = GateOp.or)
    (hor2 : (C.gates.get ⟨g2, hg2⟩).1 = GateOp.or)
    (hrA : (C.gates.get ⟨g1, hg1⟩).2.1 = a.1 ∨ (C.gates.get ⟨g1, hg1⟩).2.2 = a.1)
    (hr0 : (C.gates.get ⟨g2, hg2⟩).2.1 = n + g0 ∨ (C.gates.get ⟨g2, hg2⟩).2.2 = n + g0) :
    2 ≤ Kval C a := by
  apply Kval_two_of_direct_and_dead C hC hn hg1 hg2 hne hor1 hor2 hrA (u := n + g0) hr0
  have := Dset_and_inputs C hC hg0 a b hand ha hb
  rw [this]; simp

/-- **Gate-`0` `∧` certificate: direct `∨` reader of `a` + `∨` reader of `n+0` ⇒ `comb`.**  If the
first gate is an `∧`-gate on distinct inputs `a, b`, one `∨`-gate reads input `a` directly and a
*distinct* `∨`-gate reads the shared wire `n+0`, then `comb` holds (`2 ≤ Kval C a`).  This is the
concrete gate-`0` instance of `and_gate_orreader_shared_wire`. -/
theorem comb_and_gate0_orreader_shared {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hpos : 0 < C.gates.length)
    {a b : Fin n} (hab : a ≠ b)
    (hand : (C.gates.get ⟨0, hpos⟩).1 = GateOp.and)
    (ha : (C.gates.get ⟨0, hpos⟩).2.1 = a.1) (hb : (C.gates.get ⟨0, hpos⟩).2.2 = b.1)
    {g1 g2 : ℕ} (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length) (hne : g1 ≠ g2)
    (hor1 : (C.gates.get ⟨g1, hg1⟩).1 = GateOp.or)
    (hor2 : (C.gates.get ⟨g2, hg2⟩).1 = GateOp.or)
    (hrA : (C.gates.get ⟨g1, hg1⟩).2.1 = a.1 ∨ (C.gates.get ⟨g1, hg1⟩).2.2 = a.1)
    (hr0 : (C.gates.get ⟨g2, hg2⟩).2.1 = n + 0 ∨ (C.gates.get ⟨g2, hg2⟩).2.2 = n + 0) :
    ∃ i : Fin n, 2 ≤ Kval C i :=
  ⟨a, and_gate_orreader_shared_wire C hC (by omega) hpos hab hand ha hb hg1 hg2 hne hor1 hor2 hrA hr0⟩

/-! ### Consolidated `∧`-case dispatch

The two paper-form `DeadBothUseful` / `TwoFirstOr` predicates below name the hypotheses consumed by
the two proven `∧`-case engines (`caseA_two_of_dead_both` and `Kval_two_of_andReach_pair`).  The
dispatch theorem `comb_of_and_dispatch` then closes `comb` from a single four-way disjunction, and the
`∧`-case reduces to exhibiting that disjunction at the least useful `∧`-gate.  Exhaustive testing on
thousands of small `T_n^2`-circuits confirms the disjunction always holds there
(`DeadBothUseful` for `a` or `b`, or `TwoFirstOr` for `a` or `b`). -/

/-- Input `x` is **dead at both arguments** of some *useful* `∨`-gate (Case-A shape in `D`-set
form): a witness for `caseA_two_of_dead_both`. -/
def DeadBothUseful {n : ℕ} (C : BCirc n) (x : Fin n) : Prop :=
  ∃ G : Fin C.gates.length, (C.gates.get G).1 = GateOp.or ∧
    InCone C (n + G.val) C.out ∧
    x ∈ Dset C (C.gates.get G).2.1 ∧ x ∈ Dset C (C.gates.get G).2.2

/-- Input `x` has **two distinct first-`∨` gates** (two distinct `∨`-gates reading `∧`-reachable
wires of `x`): the witness consumed by `comb_of_andReach_pair`. -/
def TwoFirstOr {n : ℕ} (C : BCirc n) (x : Fin n) : Prop :=
  ∃ g1 g2 : ℕ, ∃ hg1 : g1 < C.gates.length, ∃ hg2 : g2 < C.gates.length, g1 ≠ g2 ∧
    (C.gates.get ⟨g1, hg1⟩).1 = GateOp.or ∧ (C.gates.get ⟨g2, hg2⟩).1 = GateOp.or ∧
    (∃ w1, w1 < n + C.gates.length ∧
      ((C.gates.get ⟨g1, hg1⟩).2.1 = w1 ∨ (C.gates.get ⟨g1, hg1⟩).2.2 = w1) ∧ AndReach C x.1 w1) ∧
    (∃ w2, w2 < n + C.gates.length ∧
      ((C.gates.get ⟨g2, hg2⟩).2.1 = w2 ∨ (C.gates.get ⟨g2, hg2⟩).2.2 = w2) ∧ AndReach C x.1 w2)

/-- `DeadBothUseful` supplies `2 ≤ Kval` via the general Case-A engine. -/
theorem DeadBothUseful.kval {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) {x : Fin n}
    (h : DeadBothUseful C x) : 2 ≤ Kval C x := by
  obtain ⟨G, hor, hcone, hd1, hd2⟩ := h
  exact caseA_two_of_dead_both C hC hn hcomp G hor hcone hd1 hd2

/-- `TwoFirstOr` supplies `2 ≤ Kval` via `Kval_two_of_andReach_pair`. -/
theorem TwoFirstOr.kval {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n)
    {x : Fin n} (h : TwoFirstOr C x) : 2 ≤ Kval C x := by
  obtain ⟨g1, g2, hg1, hg2, hne, hor1, hor2, ⟨w1, hw1, hr1, ha1⟩, ⟨w2, hw2, hr2, ha2⟩⟩ := h
  exact Kval_two_of_andReach_pair C hC hn hg1 hg2 hne hor1 hor2 hw1 hr1 ha1 hw2 hr2 ha2

/-- **Consolidated `∧`-case dispatch.**  If one of the two inputs `a, b` of an `∧`-gate is
`DeadBothUseful` (Case A) or `TwoFirstOr` (two first-`∨` gates), then `comb` holds.  Every disjunct
feeds an already-proven engine. -/
theorem comb_of_and_dispatch {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) {a b : Fin n}
    (h : DeadBothUseful C a ∨ DeadBothUseful C b ∨ TwoFirstOr C a ∨ TwoFirstOr C b) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  rcases h with h | h | h | h
  · exact ⟨a, DeadBothUseful.kval C hC hn hcomp h⟩
  · exact ⟨b, DeadBothUseful.kval C hC hn hcomp h⟩
  · exact ⟨a, TwoFirstOr.kval C hC (by omega) h⟩
  · exact ⟨b, TwoFirstOr.kval C hC (by omega) h⟩

/-! ### The `comb` ↔ sum interface and Case-A elimination

Two consequences of the proven engines, both axiom-clean: (1) `comb` is *equivalent* to the strict
sum bound `n + 1 ≤ Σ_i Kval C i` (using `Kval C i ≥ 1` for every input), which turns the remaining
crux into pure `D`-set counting; (2) under `Kval C x = 1` no *useful* `∨`-gate can be dead at both
arguments of `x` (Wegener's Case A is impossible in the "only one bad-`∨`" regime). -/

/-- If one coordinate of `f` is `≥ 2` and all are `≥ 1`, then `Σ f ≥ n + 1`. -/
theorem sum_ge_of_two {n : ℕ} (f : Fin n → ℕ) (hpos : ∀ i, 1 ≤ f i) {j : Fin n}
    (hj : 2 ≤ f j) : n + 1 ≤ Finset.univ.sum f := by
  have hsplit : Finset.univ.sum f = f j + (Finset.univ.erase j).sum f :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)).symm
  have hrest : (Finset.univ.erase j).card ≤ (Finset.univ.erase j).sum f := by
    calc (Finset.univ.erase j).card = (Finset.univ.erase j).sum (fun _ => 1) := by simp
      _ ≤ (Finset.univ.erase j).sum f := Finset.sum_le_sum (fun i _ => hpos i)
  have hcard : (Finset.univ.erase j).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  omega

/-- `comb` follows from the strict sum bound `n + 1 ≤ Σ_i Kval C i`. -/
theorem comb_of_sum {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    (hsum : n + 1 ≤ Finset.univ.sum (fun i : Fin n => Kval C i)) :
    ∃ i : Fin n, 2 ≤ Kval C i :=
  exists_ge_two_of_sum (fun i => Kval C i) (fun i => Kval_pos_all C hC hn hcomp i) hsum

/-- **The `comb` ↔ sum equivalence.**  For a `T_n^2`-circuit (`n ≥ 3`), the existence of an input
with `2 ≤ Kval C i` is equivalent to the strict sum bound `n + 1 ≤ Σ_i Kval C i`.  This converts the
remaining `∧`-case crux into pure `D`-set counting against the proven double count `sum_Kval_eq`. -/
theorem comb_iff_sum {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) :
    (∃ i : Fin n, 2 ≤ Kval C i) ↔ n + 1 ≤ Finset.univ.sum (fun i : Fin n => Kval C i) := by
  constructor
  · rintro ⟨j, hj⟩
    exact sum_ge_of_two (fun i => Kval C i) (fun i => Kval_pos_all C hC hn hcomp i) hj
  · intro hsum
    exact comb_of_sum C hC hn hcomp hsum

/-- Under `Kval C x = 1`, no *useful* `∨`-gate can have `x` dead at *both* arguments (Wegener's
Case A is impossible in the "only one bad-`∨`" regime). -/
theorem no_dead_both_of_kval_one {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) {x : Fin n} (hk : Kval C x = 1)
    (G : Fin C.gates.length) (hor : (C.gates.get G).1 = GateOp.or)
    (hcone : InCone C (n + G.val) C.out)
    (hd1 : x ∈ Dset C (C.gates.get G).2.1) (hd2 : x ∈ Dset C (C.gates.get G).2.2) :
    False := by
  have h2 := caseA_two_of_dead_both C hC hn hcomp G hor hcone hd1 hd2
  omega

/-- **Existence of a shared first-`∨` gate.**  If a wire `w` is `∧`-reachable from *both* inputs
`a` and `b`, reaches the output, and the output is not `∧`-reachable from `a`, then there is an
`∨`-gate reading a single wire `w'` that is `∧`-reachable from **both** `a` and `b`.  This is
Wegener's gate `H` (the "first `∨`-gate" lying in `Fa ∩ Fb`), and it is the object his `I,J`
analysis is phrased about. -/
theorem exists_first_or_both {n : ℕ} (C : BCirc n) (hC : C.WF) {a b : Fin n} {w : ℕ}
    (hreach : InCone C w C.out) (ha : AndReach C a.1 w) (hb : AndReach C b.1 w)
    (hnoout : ¬ AndReach C a.1 C.out) :
    ∃ (g : ℕ) (hg : g < C.gates.length), (C.gates.get ⟨g, hg⟩).1 = GateOp.or ∧
      ∃ w', w' < n + C.gates.length ∧
        ((C.gates.get ⟨g, hg⟩).2.1 = w' ∨ (C.gates.get ⟨g, hg⟩).2.2 = w') ∧
        AndReach C a.1 w' ∧ AndReach C b.1 w' := by
  have main : ∀ d, ∀ w, C.out - w = d → InCone C w C.out → AndReach C a.1 w → AndReach C b.1 w →
      ∃ (g : ℕ) (hg : g < C.gates.length), (C.gates.get ⟨g, hg⟩).1 = GateOp.or ∧
        ∃ w', w' < n + C.gates.length ∧
          ((C.gates.get ⟨g, hg⟩).2.1 = w' ∨ (C.gates.get ⟨g, hg⟩).2.2 = w') ∧
          AndReach C a.1 w' ∧ AndReach C b.1 w' := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro w _ hreach ha hb
      by_cases hout : w = C.out
      · exact absurd (hout ▸ ha) hnoout
      · obtain ⟨g, hg, hreads, hreach'⟩ := succ_gate hreach hout
        have hdle : n + g ≤ C.out := InCone.le hC hreach'
        have hgt : n + g > w := by
          rcases hreads with h | h <;> rw [← h]
          · exact (hC.1 g hg).1
          · exact (hC.1 g hg).2
        rcases hor : (C.gates.get ⟨g, hg⟩).1 with _ | _
        · have ha' : AndReach C a.1 (n + g) := by
            rcases hreads with h | h
            · exact AndReach.and1 hg hor (h ▸ ha)
            · exact AndReach.and2 hg hor (h ▸ ha)
          have hb' : AndReach C b.1 (n + g) := by
            rcases hreads with h | h
            · exact AndReach.and1 hg hor (h ▸ hb)
            · exact AndReach.and2 hg hor (h ▸ hb)
          exact ih (C.out - (n + g)) (by omega) (n + g) rfl hreach' ha' hb'
        · refine ⟨g, hg, hor, ?_⟩
          rcases hreads with h | h
          · exact ⟨w, by have := (hC.1 g hg).1; omega, Or.inl h, ha, hb⟩
          · exact ⟨w, by have := (hC.1 g hg).2; omega, Or.inr h, ha, hb⟩
  exact main (C.out - w) w rfl hreach ha hb





/-- **Usefulness-carrying shared first-`∨` gate.**  Variant of `exists_first_or_both` that also
returns `InCone C (n + g) C.out` (the gate lies on a path to the output). -/
theorem exists_first_or_both_useful {n : ℕ} (C : BCirc n) (hC : C.WF) {a b : Fin n} {w : ℕ}
    (hreach : InCone C w C.out) (ha : AndReach C a.1 w) (hb : AndReach C b.1 w)
    (hnoout : ¬ AndReach C a.1 C.out) :
    ∃ (g : ℕ) (hg : g < C.gates.length), (C.gates.get ⟨g, hg⟩).1 = GateOp.or ∧
      InCone C (n + g) C.out ∧
      ∃ w', w' < n + C.gates.length ∧
        ((C.gates.get ⟨g, hg⟩).2.1 = w' ∨ (C.gates.get ⟨g, hg⟩).2.2 = w') ∧
        AndReach C a.1 w' ∧ AndReach C b.1 w' := by
  have main : ∀ d, ∀ w, C.out - w = d → InCone C w C.out → AndReach C a.1 w → AndReach C b.1 w →
      ∃ (g : ℕ) (hg : g < C.gates.length), (C.gates.get ⟨g, hg⟩).1 = GateOp.or ∧
        InCone C (n + g) C.out ∧
        ∃ w', w' < n + C.gates.length ∧
          ((C.gates.get ⟨g, hg⟩).2.1 = w' ∨ (C.gates.get ⟨g, hg⟩).2.2 = w') ∧
          AndReach C a.1 w' ∧ AndReach C b.1 w' := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro w _ hreach ha hb
      by_cases hout : w = C.out
      · exact absurd (hout ▸ ha) hnoout
      · obtain ⟨g, hg, hreads, hreach'⟩ := succ_gate hreach hout
        have hdle : n + g ≤ C.out := InCone.le hC hreach'
        have hgt : n + g > w := by
          rcases hreads with h | h <;> rw [← h]
          · exact (hC.1 g hg).1
          · exact (hC.1 g hg).2
        rcases hor : (C.gates.get ⟨g, hg⟩).1 with _ | _
        · have ha' : AndReach C a.1 (n + g) := by
            rcases hreads with h | h
            · exact AndReach.and1 hg hor (h ▸ ha)
            · exact AndReach.and2 hg hor (h ▸ ha)
          have hb' : AndReach C b.1 (n + g) := by
            rcases hreads with h | h
            · exact AndReach.and1 hg hor (h ▸ hb)
            · exact AndReach.and2 hg hor (h ▸ hb)
          exact ih (C.out - (n + g)) (by omega) (n + g) rfl hreach' ha' hb'
        · refine ⟨g, hg, hor, hreach', ?_⟩
          rcases hreads with h | h
          · exact ⟨w, by have := (hC.1 g hg).1; omega, Or.inl h, ha, hb⟩
          · exact ⟨w, by have := (hC.1 g hg).2; omega, Or.inr h, ha, hb⟩
  exact main (C.out - w) w rfl hreach ha hb

/-- **Shared bad-`∨` at the least-useful `∧`-gate.**  At the least useful `∧`-gate on distinct
inputs `a, b`, there is a *useful* `∨`-gate `H` that is simultaneously a bad-`∨` for both `a`
and `b` (it reads a wire `∧`-reachable from both inputs).  This is Wegener's gate `H`, lying in
`Fa ∩ Fb`, and its two bad-`∨` memberships are the starting point of his `I,J` analysis. -/
theorem least_and_shared_badOr {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {g : ℕ} (hg : g < C.gates.length) (hug : Useful C g)
    {a b : Fin n} (_hab : a ≠ b)
    (hand : (C.gates.get ⟨g, hg⟩).1 = GateOp.and)
    (ha : (C.gates.get ⟨g, hg⟩).2.1 = a.1) (hb : (C.gates.get ⟨g, hg⟩).2.2 = b.1) :
    ∃ (h : ℕ) (hh : h < C.gates.length), (C.gates.get ⟨h, hh⟩).1 = GateOp.or ∧
      InCone C (n + h) C.out ∧
      isBadOr C a (C.gates.get ⟨h, hh⟩) = true ∧ isBadOr C b (C.gates.get ⟨h, hh⟩) = true := by
  have hwa : AndReach C a.1 (n + g) :=
    AndReach.and1 hg hand (by rw [ha]; exact AndReach.refl _)
  have hwb : AndReach C b.1 (n + g) :=
    AndReach.and2 hg hand (by rw [hb]; exact AndReach.refl _)
  have hnoout : ¬ AndReach C a.1 C.out := not_andReach_out C hC hn hcomp a
  obtain ⟨h, hh, hor, hcone, w', hw', hr, har, hbr⟩ :=
    exists_first_or_both_useful C hC hug hwa hwb hnoout
  exact ⟨h, hh, hor, hcone,
    andReach_or_isBadOr C hC hh hor hw' hr har,
    andReach_or_isBadOr C hC hh hor hw' hr hbr⟩

/-- **Least-useful `∧`-gate with two `∨`-readers of its own wire.**  If the least useful gate `g` is
an `∧`-gate reading distinct inputs `a, b`, and two distinct `∨`-gates both read `n + g`, then `comb`
holds (`2 ≤ Kval C a`).  This generalises `comb_and_gate0_two_orreaders` from gate `0` to the actual
least useful gate and routes through `Kval_two_of_shared_and_wire`. -/
theorem comb_least_and_two_orreaders {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    {g : ℕ} (hg : g < C.gates.length)
    {a b : Fin n} (_hab : a ≠ b)
    (hand : (C.gates.get ⟨g, hg⟩).1 = GateOp.and)
    (ha : (C.gates.get ⟨g, hg⟩).2.1 = a.1)
    {g1 g2 : ℕ} (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length) (hne : g1 ≠ g2)
    (hor1 : (C.gates.get ⟨g1, hg1⟩).1 = GateOp.or)
    (hor2 : (C.gates.get ⟨g2, hg2⟩).1 = GateOp.or)
    (hr1 : (C.gates.get ⟨g1, hg1⟩).2.1 = n + g ∨ (C.gates.get ⟨g1, hg1⟩).2.2 = n + g)
    (hr2 : (C.gates.get ⟨g2, hg2⟩).2.1 = n + g ∨ (C.gates.get ⟨g2, hg2⟩).2.2 = n + g) :
    ∃ i : Fin n, 2 ≤ Kval C i :=
  ⟨a, Kval_two_of_shared_and_wire C hC (by omega) hg hand ha hg1 hg2 hne hor1 hor2 hr1 hr2⟩

/-- **Two direct `∨`-readers of an input give `Kval ≥ 2`.**  If two distinct `∨`-gates both read the
input wire `x.1` directly, then each is a first-`∨` gate for `x` (`AndReach.refl`), so
`Kval_two_of_andReach_pair` gives `2 ≤ Kval C x`. -/
theorem Kval_two_of_two_direct_orreaders {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n)
    {x : Fin n} {g1 g2 : ℕ} (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length) (hne : g1 ≠ g2)
    (hor1 : (C.gates.get ⟨g1, hg1⟩).1 = GateOp.or)
    (hor2 : (C.gates.get ⟨g2, hg2⟩).1 = GateOp.or)
    (hr1 : (C.gates.get ⟨g1, hg1⟩).2.1 = x.1 ∨ (C.gates.get ⟨g1, hg1⟩).2.2 = x.1)
    (hr2 : (C.gates.get ⟨g2, hg2⟩).2.1 = x.1 ∨ (C.gates.get ⟨g2, hg2⟩).2.2 = x.1) :
    2 ≤ Kval C x :=
  Kval_two_of_andReach_pair C hC hn hg1 hg2 hne hor1 hor2
    (by have := x.2; omega) hr1 (AndReach.refl x.1)
    (by have := x.2; omega) hr2 (AndReach.refl x.1)

/-- **`comb` from a single `Kval ≠ 1`.**  Since `Kval C i ≥ 1` for every input of a `T_n^2`-circuit,
any input with `Kval C i ≠ 1` already has `2 ≤ Kval C i`.  This crystallises the whole crux: closing
`comb` is exactly ruling out `∀ i, Kval C i = 1`. -/
theorem comb_of_exists_kval_ne_one {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    (h : ∃ i : Fin n, Kval C i ≠ 1) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  obtain ⟨i, hi⟩ := h
  have hpos := Kval_pos_all C hC hn hcomp i
  exact ⟨i, by omega⟩

/-- **`comb` from `¬(∀ i, Kval = 1)`.**  Equivalently, if not *every* input has exactly one bad-`∨`
gate, then `comb` holds.  This is the sharp form of the reduction used by `yao_bound_assuming`. -/
theorem comb_of_not_all_one {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    (h : ¬ ∀ i : Fin n, Kval C i = 1) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  by_contra hcon
  have hcon' : ∀ i : Fin n, ¬ 2 ≤ Kval C i := by
    intro i hi; exact hcon ⟨i, hi⟩
  exact h (fun i => by have h1 := hcon' i; have h0 := Kval_pos_all C hC hn hcomp i; omega)

/-- **Least-useful `∧`-gate interface.**  At an `∧`-gate on distinct inputs `a, b`, if not both
`Kval C a = 1` and `Kval C b = 1`, then `comb` holds immediately (the non-`1` one is `≥ 2`).  Hence
the entire `∧`-case reduces to ruling out `Kval C a = 1 ∧ Kval C b = 1` — Wegener's `I,J` step. -/
theorem comb_of_least_and_not_both_one {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) {a b : Fin n}
    (h : Kval C a ≠ 1 ∨ Kval C b ≠ 1) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  rcases h with h | h
  · obtain ⟨i, hi⟩ : ∃ i, Kval C i ≠ 1 := ⟨a, h⟩
    exact comb_of_exists_kval_ne_one C hC hn hcomp ⟨i, hi⟩
  · obtain ⟨i, hi⟩ : ∃ i, Kval C i ≠ 1 := ⟨b, h⟩
    exact comb_of_exists_kval_ne_one C hC hn hcomp ⟨i, hi⟩





/-- **General `AndReach` deadness.**  If `w` is reachable from wire `x` along an `∧`-only path and
`x` evaluates to `false` at an arbitrary point `z`, then `w` evaluates to `false` at `z` too.  This
generalises `AndReach.dead_of_dead` (which fixes `z = uPt a`) to any assignment. -/
theorem AndReach.evW_false {n : ℕ} (C : BCirc n) (hC : C.WF) {x w : ℕ}
    (h : AndReach C x w) (z : Fin n → Bool) (hx : BCirc.evW C z x = false) :
    BCirc.evW C z w = false := by
  revert hx
  induction h with
  | refl => intro hx; exact hx
  | and1 hg hand h' ih =>
    intro hx
    rw [BCirc.evW_gate C hC z _ hg, hand, gapp_and, ih hx]; simp
  | and2 hg hand h' ih =>
    intro hx
    rw [BCirc.evW_gate C hC z _ hg, hand, gapp_and, ih hx]; simp

/-- If input `b` `∧`-reaches a gate wire `w`, then `w` is `false` at every point where `b` is
`false`. -/
theorem andReach_gate_false {n : ℕ} (C : BCirc n) (hC : C.WF) {b : Fin n} {w : ℕ}
    (h : AndReach C b.1 w) (hn : 2 ≤ n) (z : Fin n → Bool) (hb : z b = false) :
    BCirc.evW C z w = false := by
  apply AndReach.evW_false C hC h z
  rw [RSt.evW_input C b.2]; exact hb

/-- **Wegener's Case B semantic contradiction.**  Suppose `a ≠ b` are inputs, `J ≥ n` is a wire
reaching the output, `J` "cuts" every `a`-path (the `beval_indep_of_cut` hypothesis `hcut`), and `b`
`∧`-reaches `J`.  Then `T_n^2` would be independent of `a` when `b = 0`, which is false.  Hence
`False`. -/
theorem caseB_semantic_contra {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {a b : Fin n} (hab : a ≠ b) {J : ℕ} (hJg : n ≤ J)
    (hJout : InCone C J C.out)
    (hcut : ∀ (k : ℕ) (hk : k < C.gates.length), InCone C J (n + k) →
        (InCone C J (C.gates.get ⟨k, hk⟩).2.1 ∨ ¬ InCone C a.1 (C.gates.get ⟨k, hk⟩).2.1) ∧
        (InCone C J (C.gates.get ⟨k, hk⟩).2.2 ∨ ¬ InCone C a.1 (C.gates.get ⟨k, hk⟩).2.2))
    (hbJ : AndReach C b.1 J) :
    False := by
  obtain ⟨c, hca, hcb⟩ := exists_third hn hab
  -- two points agreeing off `a`, both with `b = false`, `J = false`.
  let z : Fin n → Bool := fun j => decide (j = a ∨ j = c)
  let z' : Fin n → Bool := fun j => decide (j = c)
  have hagree : ∀ j, j ≠ a → z j = z' j := by
    intro j hj; simp only [z, z']
    by_cases hjc : j = c
    · rw [hjc]; simp
    · have hja : ¬ (j = a ∨ j = c) := by rintro (h|h); exact hj h; exact hjc h
      rw [decide_eq_false_iff_not.mpr hja, decide_eq_false_iff_not.mpr hjc]
  have hzb : z b = false := by
    simp only [z, decide_eq_false_iff_not]; rintro (h|h); exact hab h.symm; exact hcb h.symm
  have hzb' : z' b = false := by
    simp only [z', decide_eq_false_iff_not]; exact (fun h => hcb h.symm)
  have hJz : BCirc.evW C z J = false := andReach_gate_false C hC hbJ (by omega) z hzb
  have hJz' : BCirc.evW C z' J = false := andReach_gate_false C hC hbJ (by omega) z' hzb'
  have hw0eq : BCirc.evW C z J = BCirc.evW C z' J := by rw [hJz, hJz']
  have hbev := beval_indep_of_cut C hC hJg hJout hcut z z' hagree hw0eq
  have hwz : weight z = 2 := by
    apply weight_two z a c (fun h => hca h.symm)
    · simp [z]
    · simp [z]
    · intro j hja hjc; simp only [z, decide_eq_false_iff_not]; rintro (h|h); exact hja h; exact hjc h
  have hwz' : weight z' = 1 := by
    apply weight_one z' c
    · simp [z']
    · intro j hj; simp only [z', decide_eq_false_iff_not]; exact hj
  have e1 := hcomp z; have e2 := hcomp z'
  rw [show threshold n 2 z = true from threshold_two_true z (by rw [hwz])] at e1
  rw [show threshold n 2 z' = false from threshold_two_false z' (by rw [hwz']; norm_num)] at e2
  rw [hbev] at e1
  rw [e2] at e1
  exact Bool.noConfusion e1




/-- **Cut independence, output-restricted form.**  Same as `beval_indep_of_cut`, but the structural
cut hypothesis is only required for gates `k` that are *both* downstream of the cut wire `w0` and
reach the output.  This is the form that Wegener's domination argument supplies (every `a`-descendant
path to the output passes through `w0`), and it is all the induction ever uses. -/
theorem beval_indep_of_cut2 {n : ℕ} (C : BCirc n) (hC : C.WF)
    {a : Fin n} {w0 : ℕ} (hw0g : n ≤ w0)
    (hw0out : InCone C w0 C.out)
    (hcut : ∀ (k : ℕ) (hk : k < C.gates.length), InCone C w0 (n + k) → InCone C (n + k) C.out →
        (InCone C w0 (C.gates.get ⟨k, hk⟩).2.1 ∨ ¬ InCone C a.1 (C.gates.get ⟨k, hk⟩).2.1) ∧
        (InCone C w0 (C.gates.get ⟨k, hk⟩).2.2 ∨ ¬ InCone C a.1 (C.gates.get ⟨k, hk⟩).2.2))
    (x x' : Fin n → Bool) (hagree : ∀ j, j ≠ a → x j = x' j)
    (hw0eq : BCirc.evW C x w0 = BCirc.evW C x' w0) :
    BCirc.beval C x = BCirc.beval C x' := by
  have key : ∀ w, w < n + C.gates.length → InCone C w C.out →
      (InCone C w0 w ∨ ¬ InCone C a.1 w) → BCirc.evW C x w = BCirc.evW C x' w := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hwlen hwout hcase
      by_cases hwn : w < n
      · rw [RSt.evW_input C hwn, RSt.evW_input C hwn]
        apply hagree
        intro heq
        have hw : w = a.1 := congrArg Fin.val heq
        rcases hcase with hc | hna
        · have hwa : w = w0 := incone_input_eq hc hwn
          omega
        · exact hna (hw.symm ▸ InCone.input a.1)
      · push_neg at hwn
        set g := w - n with hgdef
        have hgn : w = n + g := by omega
        have hg : g < C.gates.length := by omega
        rw [hgn, BCirc.evW_gate C hC x g hg, BCirc.evW_gate C hC x' g hg]
        congr 1
        · have hlt : (C.gates.get ⟨g, hg⟩).2.1 < w := by rw [hgn]; exact (hC.1 g hg).1
          have hlen : (C.gates.get ⟨g, hg⟩).2.1 < n + C.gates.length := by
            have := (hC.1 g hg).1; omega
          have hout' : InCone C (C.gates.get ⟨g, hg⟩).2.1 C.out := by
            rw [hgn] at hwout
            exact InCone.trans1 (InCone.arg1 hg (InCone.input _)) hwout
          have hcase' : InCone C w0 (C.gates.get ⟨g, hg⟩).2.1 ∨
              ¬ InCone C a.1 (C.gates.get ⟨g, hg⟩).2.1 := by
            rcases hcase with hc | hna
            · exact (hcut g hg (hgn ▸ hc) (hgn ▸ hwout)).1
            · right
              intro hca
              exact hna (by rw [hgn]; exact InCone.trans1 hca (InCone.arg1 hg (InCone.input _)))
          exact ih _ hlt hlen hout' hcase'
        · have hlt : (C.gates.get ⟨g, hg⟩).2.2 < w := by rw [hgn]; exact (hC.1 g hg).2
          have hlen : (C.gates.get ⟨g, hg⟩).2.2 < n + C.gates.length := by
            have := (hC.1 g hg).2; omega
          have hout' : InCone C (C.gates.get ⟨g, hg⟩).2.2 C.out := by
            rw [hgn] at hwout
            exact InCone.trans1 (InCone.arg2 hg (InCone.input _)) hwout
          have hcase' : InCone C w0 (C.gates.get ⟨g, hg⟩).2.2 ∨
              ¬ InCone C a.1 (C.gates.get ⟨g, hg⟩).2.2 := by
            rcases hcase with hc | hna
            · exact (hcut g hg (hgn ▸ hc) (hgn ▸ hwout)).2
            · right
              intro hca
              exact hna (by rw [hgn]; exact InCone.trans1 hca (InCone.arg2 hg (InCone.input _)))
          exact ih _ hlt hlen hout' hcase'
  exact key C.out hC.2 (InCone.input _) (Or.inl hw0out)

/-- **Domination ⇒ output-restricted cut.** -/
theorem hcut2_of_domination {n : ℕ} (C : BCirc n) (hC : C.WF) {a : Fin n} {J : ℕ}
    (hJout : InCone C J C.out)
    (hdom : ∀ (w : ℕ), InCone C a.1 w → InCone C w C.out → InCone C J w) :
    ∀ (k : ℕ) (hk : k < C.gates.length), InCone C J (n + k) → InCone C (n + k) C.out →
        (InCone C J (C.gates.get ⟨k, hk⟩).2.1 ∨ ¬ InCone C a.1 (C.gates.get ⟨k, hk⟩).2.1) ∧
        (InCone C J (C.gates.get ⟨k, hk⟩).2.2 ∨ ¬ InCone C a.1 (C.gates.get ⟨k, hk⟩).2.2) := by
  intro k hk hJk houtk
  constructor
  · by_cases hca : InCone C a.1 (C.gates.get ⟨k, hk⟩).2.1
    · left
      apply hdom _ hca
      exact InCone.trans1 (InCone.arg1 hk (InCone.input _)) houtk
    · right; exact hca
  · by_cases hca : InCone C a.1 (C.gates.get ⟨k, hk⟩).2.2
    · left
      apply hdom _ hca
      exact InCone.trans1 (InCone.arg2 hk (InCone.input _)) houtk
    · right; exact hca

/-- **Case B closed from domination (output-restricted cut).** -/
theorem caseB_semantic_contra2 {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {a b : Fin n} (hab : a ≠ b) {J : ℕ} (hJg : n ≤ J)
    (hJout : InCone C J C.out)
    (hdom : ∀ (w : ℕ), InCone C a.1 w → InCone C w C.out → InCone C J w)
    (hbJ : AndReach C b.1 J) : False := by
  obtain ⟨c, hca, hcb⟩ := exists_third hn hab
  let z : Fin n → Bool := fun j => decide (j = a ∨ j = c)
  let z' : Fin n → Bool := fun j => decide (j = c)
  have hagree : ∀ j, j ≠ a → z j = z' j := by
    intro j hj; simp only [z, z']
    by_cases hjc : j = c
    · rw [hjc]; simp
    · have hja : ¬ (j = a ∨ j = c) := by rintro (h|h); exact hj h; exact hjc h
      rw [decide_eq_false_iff_not.mpr hja, decide_eq_false_iff_not.mpr hjc]
  have hzb : z b = false := by
    simp only [z, decide_eq_false_iff_not]; rintro (h|h); exact hab h.symm; exact hcb h.symm
  have hzb' : z' b = false := by
    simp only [z', decide_eq_false_iff_not]; exact (fun h => hcb h.symm)
  have hJz : BCirc.evW C z J = false := andReach_gate_false C hC hbJ (by omega) z hzb
  have hJz' : BCirc.evW C z' J = false := andReach_gate_false C hC hbJ (by omega) z' hzb'
  have hw0eq : BCirc.evW C z J = BCirc.evW C z' J := by rw [hJz, hJz']
  have hbev := beval_indep_of_cut2 C hC hJg hJout (hcut2_of_domination C hC hJout hdom) z z' hagree hw0eq
  have hwz : weight z = 2 := by
    apply weight_two z a c (fun h => hca h.symm)
    · simp [z]
    · simp [z]
    · intro j hja hjc; simp only [z, decide_eq_false_iff_not]; rintro (h|h); exact hja h; exact hjc h
  have hwz' : weight z' = 1 := by
    apply weight_one z' c
    · simp [z']
    · intro j hj; simp only [z', decide_eq_false_iff_not]; exact hj
  have e1 := hcomp z; have e2 := hcomp z'
  rw [show threshold n 2 z = true from threshold_two_true z (by rw [hwz])] at e1
  rw [show threshold n 2 z' = false from threshold_two_false z' (by rw [hwz']; norm_num)] at e2
  rw [hbev] at e1
  rw [e2] at e1
  exact Bool.noConfusion e1




/-- **`Kval a = 1` rules out both arguments of a useful `∨`-gate being dead at `a`.**  If `G` is a
useful `∨`-gate and `a` is dead at *both* its arguments, then `2 ≤ Kval C a` (`caseA_two_of_dead_both`),
contradicting `Kval C a = 1`.  This is Wegener's "Case A cannot happen in the single-bad-`∨`
regime". -/
theorem kval_one_not_dead_both {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {a : Fin n} (G : Fin C.gates.length)
    (hor : (C.gates.get G).1 = GateOp.or)
    (hcone : InCone C (n + G.val) C.out)
    (h1 : Kval C a = 1) :
    ¬ (a ∈ Dset C (C.gates.get G).2.1 ∧ a ∈ Dset C (C.gates.get G).2.2) := by
  rintro ⟨hd1, hd2⟩
  have := caseA_two_of_dead_both C hC hn hcomp G hor hcone hd1 hd2
  omega

/-- **`Kval a = 1` confines `a` to exactly one argument of the frontier `∨`-gate.**  If `G` is a
useful `∨`-gate whose `D`-union covers `a`, and `Kval C a = 1`, then `a` is dead at *exactly one* of
`G`'s two arguments.  (Both dead is impossible by `kval_one_not_dead_both`; at least one is dead
because `G` covers `a`.) -/
theorem kval_one_exactly_one_arg {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {a : Fin n} (G : Fin C.gates.length)
    (hor : (C.gates.get G).1 = GateOp.or)
    (hcone : InCone C (n + G.val) C.out)
    (hmem : a ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2))
    (h1 : Kval C a = 1) :
    (a ∈ Dset C (C.gates.get G).2.1 ∧ a ∉ Dset C (C.gates.get G).2.2) ∨
    (a ∉ Dset C (C.gates.get G).2.1 ∧ a ∈ Dset C (C.gates.get G).2.2) := by
  have hnb := kval_one_not_dead_both C hC hn hcomp G hor hcone h1
  rw [Finset.mem_union] at hmem
  rcases hmem with h | h
  · refine Or.inl ⟨h, ?_⟩
    intro h2; exact hnb ⟨h, h2⟩
  · refine Or.inr ⟨?_, h⟩
    intro h1'; exact hnb ⟨h1', h⟩

/-- **`Kval a = 1` ⇒ `a` survives the frontier `∨`-gate.**  If `G` is a useful `∨`-gate covering `a`
and `Kval C a = 1`, then the output wire `n + G` is *live* at `a` (`a ∉ D(n+G)`); otherwise
`kval_two_of_frontier_dead` would give `2 ≤ Kval C a`. -/
theorem kval_one_survives_frontier {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {a : Fin n} (G : Fin C.gates.length)
    (hor : (C.gates.get G).1 = GateOp.or)
    (hcone : InCone C (n + G.val) C.out)
    (hmem : a ∈ (Dset C (C.gates.get G).2.1 ∪ Dset C (C.gates.get G).2.2))
    (h1 : Kval C a = 1) :
    a ∉ Dset C (n + G.val) := by
  intro hdeadG
  have hdeadAt : DeadAt C a (n + G.val) := (mem_Dset C _ a).mp hdeadG
  have := kval_two_of_frontier_dead C hC hn hcomp G hor hmem hdeadAt hcone
  omega



/-- **Uniqueness upgrade of `Kval_one_unique`.**  When `Kval C i = 1`, the unique bad-`∨` gate is
the *only* `∨`-gate whose `D`-union contains `i`.  Hence two distinct bad-`∨` gates for `i` are
impossible. -/
theorem kval_one_no_second {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) (i : Fin n)
    (h1 : Kval C i = 1) {g1 g2 : ℕ} (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length)
    (hne : g1 ≠ g2)
    (hor1 : (C.gates.get ⟨g1, hg1⟩).1 = GateOp.or)
    (hor2 : (C.gates.get ⟨g2, hg2⟩).1 = GateOp.or)
    (h1c : i ∈ (Dset C (C.gates.get ⟨g1, hg1⟩).2.1 ∪ Dset C (C.gates.get ⟨g1, hg1⟩).2.2))
    (h2c : i ∈ (Dset C (C.gates.get ⟨g2, hg2⟩).2.1 ∪ Dset C (C.gates.get ⟨g2, hg2⟩).2.2)) :
    False := by
  have hb1 : isBadOr C i (C.gates.get ⟨g1, hg1⟩) = true := by
    rw [isBadOr_eq]; simp only [hor1, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    rcases Finset.mem_union.mp h1c with h | h <;> [left; right] <;> exact h
  have hb2 : isBadOr C i (C.gates.get ⟨g2, hg2⟩) = true := by
    rw [isBadOr_eq]; simp only [hor2, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    rcases Finset.mem_union.mp h2c with h | h <;> [left; right] <;> exact h
  have := Kval_ge_two_of_two_pos C hC hn i hg1 hg2 hne hb1 hb2
  omega



/-- **The unique bad-`∨` gate is the first-`∨` gate `H` of the `∧`-cone.**  If `Kval C a = 1` and
`H` is a `∨`-gate reading an `∧`-reachable wire of `a` (so `H` is a bad-`∨` for `a`), then `H` is the
*unique* bad-`∨` gate for `a`: every `∨`-gate whose `D`-union contains `a` has the same value as `H`
in the gate list.  In particular `H` is useful. -/
theorem kval_one_unique_eq_H {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) {a : Fin n}
    (h1 : Kval C a = 1) {H : ℕ} (hH : H < C.gates.length)
    (hHor : (C.gates.get ⟨H, hH⟩).1 = GateOp.or)
    (hHcov : a ∈ (Dset C (C.gates.get ⟨H, hH⟩).2.1 ∪ Dset C (C.gates.get ⟨H, hH⟩).2.2))
    {G : ℕ} (hG : G < C.gates.length)
    (hGor : (C.gates.get ⟨G, hG⟩).1 = GateOp.or)
    (hGcov : a ∈ (Dset C (C.gates.get ⟨G, hG⟩).2.1 ∪ Dset C (C.gates.get ⟨G, hG⟩).2.2)) :
    (C.gates.get ⟨G, hG⟩) = (C.gates.get ⟨H, hH⟩) := by
  obtain ⟨H', hH'mem, hH'or, hH'cov, huniq⟩ := Kval_one_unique C hC hn a h1
  -- H' is the unique bad-∨; both H and G equal H'.
  have hHeq : (C.gates.get ⟨H, hH⟩) = H' := by
    have := huniq (C.gates.get ⟨H, hH⟩) (List.get_mem _ _) hHor hHcov
    exact this
  have hGeq : (C.gates.get ⟨G, hG⟩) = H' := by
    have := huniq (C.gates.get ⟨G, hG⟩) (List.get_mem _ _) hGor hGcov
    exact this
  rw [hGeq, hHeq]


/-! ### Reduction of `comb` to a shared `D`-union pair

`Kval C i` counts the `∨`-gates whose `D`-union `D(arg1) ∪ D(arg2)` contains `i` (`Kval_eq_sumOR`).
Hence `comb` (`∃ i, 2 ≤ Kval C i`) is *exactly* the statement that two distinct `∨`-gates have
`D`-unions with a nonempty intersection.  The two lemmas below record this combinatorial form; they
reduce the whole Yao ladder to a single pure `D`-set statement about the `∨`-gates of a `T_n^2`-circuit.

* `comb_of_shared_union` — two distinct `∨`-gates whose `D`-unions both contain one input `x` give
  `2 ≤ Kval C x` (both are bad-`∨` gates for `x`);
* `comb_of_useful_or_dead_output` — a *useful* `∨`-gate (`n + G` reaches the output) whose output wire
  is dead at some input `a` gives `2 ≤ Kval C a`: since `D(n + G) = D(arg1) ∩ D(arg2)` for an
  `∨`-gate, `a` is dead at *both* arguments, so `caseA_two_of_dead_both` applies. -/

/-- **Shared `D`-union pair ⇒ `comb`.**  If `x` lies in the `D`-union of two distinct `∨`-gates `g`,
`h`, then both are bad-`∨` gates for `x`, so `2 ≤ Kval C x`.  This is the direct combinatorial form
of `comb` via the counting identity `Kval_eq_sumOR`. -/
theorem comb_of_shared_union {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n)
    {g h : ℕ} (hg : g < C.gates.length) (hh : h < C.gates.length) (hne : g ≠ h)
    (hor : (C.gates.get ⟨g, hg⟩).1 = GateOp.or) (hor' : (C.gates.get ⟨h, hh⟩).1 = GateOp.or)
    {x : Fin n}
    (hxg : x ∈ (Dset C (C.gates.get ⟨g, hg⟩).2.1 ∪ Dset C (C.gates.get ⟨g, hg⟩).2.2))
    (hxh : x ∈ (Dset C (C.gates.get ⟨h, hh⟩).2.1 ∪ Dset C (C.gates.get ⟨h, hh⟩).2.2)) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  have hb1 : isBadOr C x (C.gates.get ⟨g, hg⟩) = true := by
    rw [isBadOr_eq]; simp only [hor, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    rcases Finset.mem_union.mp hxg with h | h <;> [left; right] <;> exact h
  have hb2 : isBadOr C x (C.gates.get ⟨h, hh⟩) = true := by
    rw [isBadOr_eq]; simp only [hor', decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    rcases Finset.mem_union.mp hxh with h | h <;> [left; right] <;> exact h
  exact ⟨x, Kval_ge_two_of_two_pos C hC hn x hg hh hne hb1 hb2⟩

/-- **Useful `∨`-gate with dead output ⇒ `comb`.**  If an `∨`-gate `G` reaches the output and its
output wire `n + G` is dead at some input `a` (i.e. `a ∈ Dset C (n + G)`), then `a` is dead at both
arguments of `G` (`D(n + G) = D(arg1) ∩ D(arg2)`), so `caseA_two_of_dead_both` gives `2 ≤ Kval C a`. -/
theorem comb_of_useful_or_dead_output {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    (G : Fin C.gates.length) (hor : (C.gates.get G).1 = GateOp.or)
    (hcone : InCone C (n + G.val) C.out)
    (hne : (Dset C (n + G.val)).Nonempty) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨h1, h2⟩ := (Dset_gate_or C hC G.isLt hor a).mp ha
  exact ⟨a, caseA_two_of_dead_both C hC hn hcomp G hor hcone h1 h2⟩

/-- **`comb` from the "`D`-union pair" predicate.**  Packaging of `comb_of_shared_union` as a
predicate on `C`: if there exist two distinct `∨`-gates with intersecting `D`-unions, `comb`
holds, hence (by `yao_bound_assuming`) the `2n − 4` lower bound. -/
theorem exists_shared_or_union_iff_comb {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) :
    (∃ (g h : ℕ) (hg : g < C.gates.length) (hh : h < C.gates.length), g ≠ h ∧
        (C.gates.get ⟨g, hg⟩).1 = GateOp.or ∧ (C.gates.get ⟨h, hh⟩).1 = GateOp.or ∧
        ((Dset C (C.gates.get ⟨g, hg⟩).2.1 ∪ Dset C (C.gates.get ⟨g, hg⟩).2.2) ∩
          (Dset C (C.gates.get ⟨h, hh⟩).2.1 ∪ Dset C (C.gates.get ⟨h, hh⟩).2.2)).Nonempty) →
    ∃ i : Fin n, 2 ≤ Kval C i := by
  rintro ⟨g, h, hg, hh, hne, hor, hor', ⟨x, hx⟩⟩
  rw [Finset.mem_inter] at hx
  exact comb_of_shared_union C hC hn hg hh hne hor hor' hx.1 hx.2


/-! ### End-to-end reduction of the Yao bound to `HasSharedOrUnion`

`HasSharedOrUnion C` is the pure `D`-set statement "two distinct `∨`-gates of `C` have intersecting
`D`-unions".  The theorem `yao_bound_of_shared_union` shows the entire Yao lower bound
`C∨(T_n^2) ≥ 2n − 4` follows once this is known for every `T_m^2`-circuit (`m ≥ 3`), by feeding
`comb_of_shared_union` into `yao_bound_assuming`. -/

/-- **Shared `∨`-union predicate.**  Two distinct `∨`-gates of `C` have `D`-unions with nonempty
intersection (equivalently, some input lies in the `D`-unions of two different `∨`-gates). -/
def HasSharedOrUnion {n : ℕ} (C : BCirc n) : Prop :=
  ∃ (g h : ℕ) (hg : g < C.gates.length) (hh : h < C.gates.length), g ≠ h ∧
    (C.gates.get ⟨g, hg⟩).1 = GateOp.or ∧ (C.gates.get ⟨h, hh⟩).1 = GateOp.or ∧
    ((Dset C (C.gates.get ⟨g, hg⟩).2.1 ∪ Dset C (C.gates.get ⟨g, hg⟩).2.2) ∩
      (Dset C (C.gates.get ⟨h, hh⟩).2.1 ∪ Dset C (C.gates.get ⟨h, hh⟩).2.2)).Nonempty

/-- **The Yao lower bound reduces to `HasSharedOrUnion`.**  If every `T_m^2`-circuit (`m ≥ 3`) has two
`∨`-gates with intersecting `D`-unions, then `C∨(T_n^2) ≥ 2n − 4` for all `n ≥ 2`.  This is
`yao_bound_assuming` fed by `comb_of_shared_union`, so the entire lower bound now hinges on the single
pure-`D`-set fact `HasSharedOrUnion`. -/
theorem yao_bound_of_shared_union
    (h : ∀ {m : ℕ} (C : BCirc m), C.WF → (∀ z, BCirc.beval C z = threshold m 2 z) → 3 ≤ m →
      HasSharedOrUnion C) :
    ∀ (n : ℕ), 2 ≤ n → ∀ (C : BCirc n), C.WF → (∀ z, BCirc.beval C z = threshold n 2 z) →
      2 * n - 4 ≤ orCount C.gates := by
  apply yao_bound_assuming
  intro m C hC hcomp hm
  obtain ⟨g, hh, hg, hhh, hne, hor, hor', hne2⟩ := h C hC hcomp hm
  obtain ⟨x, hx⟩ := hne2
  rw [Finset.mem_inter] at hx
  exact comb_of_shared_union C hC (by omega) hg hhh hne hor hor' hx.1 hx.2


/-! ### Wegener's elimination scheme (pp. 154–155), steps (1)–(3.3)

This section formalises the paper's proof scheme *verbatim*, isolated from the `D`-set bookkeeping
so that each numbered step of the paper has a named lemma and each definition matches the paper's
object rather than a convenient variant.

* **Step (1)** “let `G` be the first gate of the circuit; its predecessors are different variables
  `x_i`, `x_j`”: `BCirc.gate_zero_args_are_inputs` (both arguments are input variables `< n`).
* **Step (2)** “the outdegree of `x_i` is at least `2`”: `arg_has_other_reader`.
* **Step (3)** the set `S` of “the first `∨`-gates on the paths from `x_i`”, including the empty
  `∧`-path (an `∨`-gate reading `x_i` directly): `FirstOr C a g`.
* **Step (3.1)** `S ≠ ∅` (otherwise `x_a = 0` would make the output constant `0`):
  `exists_firstOr`.
* **Step (3.2)** if `S` has two distinct elements, then `x_a = 0` eliminates at least two `∨`-gates,
  i.e. `2 ≤ Kval C a`: `two_firstOr_kval`.
* **Step (3.3)** the only remaining case is that `S = {H}` is a singleton:
  `comb_or_unique_firstOr` — and in that case `H` is automatically *useful* (it is the element of `S`
  produced by the walk towards the output), which is what Case A/B need.

`FirstOr C a g` is literally the paper's relation “`g` is an `∨`-gate entered by a path from `x_a`
consisting of `∧`-gates”. Since `Kval C i` counts exactly the `∨`-gates that disappear when `x_i` is
set to `0` (`orCount_top`, `restrict_computes_T`), step (3.2) is exactly “at least two `∨`-gates are
eliminated”. -/

/-- **The set `S` of first `∨`-gates on the `∧`-paths from `a`** (Wegener's step (3)): a `∨`-gate
whose one argument is a wire `∧`-reachable from `a`.  The empty `∧`-path (`w = a.1`, via
`AndReach.refl`) is the paper's “`x_i` enters some `∨`-gate” directly.  This is `S` itself — no
usefulness is required, since the paper only proves usefulness in the singleton case (3.3). -/
def FirstOr {n : ℕ} (C : BCirc n) (a : Fin n) (g : ℕ) : Prop :=
  ∃ hg : g < C.gates.length,
    (C.gates.get ⟨g, hg⟩).1 = GateOp.or ∧
      ∃ w : ℕ, w < n + C.gates.length ∧
        ((C.gates.get ⟨g, hg⟩).2.1 = w ∨ (C.gates.get ⟨g, hg⟩).2.2 = w) ∧ AndReach C a.1 w

/-- **Step (3.1): `S` contains a useful element.**  Walking forward from any wire `∧`-reachable from
`a` towards the output, the walk must meet an `∨`-gate: were every gate on the way an `∧`-gate, the
output would be `∧`-reachable from `a`, contradicting `not_andReach_out` — the paper's “otherwise
`x_i = 0` would replace `T_n^2` by `0`”.  The gate found is an element of `S` (`FirstOr`) whose
output still reaches the output (`InCone`). -/
theorem exists_firstOr (C : BCirc n) (hC : C.WF) {a : Fin n} {w : ℕ}
    (hreach : InCone C w C.out) (hareach : AndReach C a.1 w)
    (hnoout : ¬ AndReach C a.1 C.out) :
    ∃ g : ℕ, FirstOr C a g ∧ InCone C (n + g) C.out := by
  have main : ∀ d, ∀ v, C.out - v = d → InCone C v C.out → AndReach C a.1 v →
      ∃ g : ℕ, FirstOr C a g ∧ InCone C (n + g) C.out := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro v _ hreachv hareachv
      by_cases hout : v = C.out
      · exact absurd (hout ▸ hareachv) hnoout
      · obtain ⟨g, hg, hreads, hreach'⟩ := succ_gate hreachv hout
        have hdle : n + g ≤ C.out := InCone.le hC hreach'
        have hgt : v < n + g := by
          rcases hreads with h | h <;> rw [← h]
          · exact (hC.1 g hg).1
          · exact (hC.1 g hg).2
        rcases hor : (C.gates.get ⟨g, hg⟩).1 with _ | _
        · have har' : AndReach C a.1 (n + g) := by
            rcases hreads with h | h
            · exact AndReach.and1 hg hor (h ▸ hareachv)
            · exact AndReach.and2 hg hor (h ▸ hareachv)
          exact ih (C.out - (n + g)) (by omega) (n + g) rfl hreach' har'
        · refine ⟨g, ⟨hg, hor, v, by omega, ?_, hareachv⟩, hreach'⟩
          rcases hreads with h | h
          · exact Or.inl h
          · exact Or.inr h
  exact main (C.out - w) w rfl hreach hareach

/-- Step (3.1) for an essential input of a `T_n^2`-circuit: `a` reaches the output, so `S ≠ ∅`. -/
theorem exists_firstOr_input (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) (a : Fin n)
    (hreach : InCone C a.1 C.out) :
    ∃ g : ℕ, FirstOr C a g ∧ InCone C (n + g) C.out :=
  exists_firstOr C hC hreach (AndReach.refl a.1) (not_andReach_out C hC hn hcomp a)

/-- **Step (3.2): two distinct first-`∨` gates ⇒ `2 ≤ Kval C a`.**  Two elements of `S` are two
distinct `∨`-gates reading `∧`-cone wires of `a`, both of which disappear when `x_a = 0`. -/
theorem two_firstOr_kval (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) {a : Fin n} {g1 g2 : ℕ}
    (hne : g1 ≠ g2) (h1 : FirstOr C a g1) (h2 : FirstOr C a g2) :
    2 ≤ Kval C a := by
  obtain ⟨hg1, hor1, w1, hw1, hr1, ha1⟩ := h1
  obtain ⟨hg2, hor2, w2, hw2, hr2, ha2⟩ := h2
  exact Kval_two_of_andReach_pair C hC hn hg1 hg2 hne hor1 hor2 hw1 hr1 ha1 hw2 hr2 ha2

/-- **Steps (3.1)–(3.3) packaged.**  Either `comb` holds, or `S` is a *singleton* `{H}` — exactly
the paper's “the only case to be considered is that one where only one such `∨`-gate `H` exists” —
and this `H` is a useful element of `S`. -/
theorem comb_or_unique_firstOr (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) {a : Fin n}
    (hreach : InCone C a.1 C.out) (hnoout : ¬ AndReach C a.1 C.out) :
    (∃ i : Fin n, 2 ≤ Kval C i) ∨
      ∃ H : ℕ, FirstOr C a H ∧ InCone C (n + H) C.out ∧ ∀ H', FirstOr C a H' → H' = H := by
  obtain ⟨H, hH, hHcone⟩ := exists_firstOr C hC hreach (AndReach.refl a.1) hnoout
  by_cases h2 : ∃ H', FirstOr C a H' ∧ H' ≠ H
  · obtain ⟨H', hH', hne⟩ := h2
    exact Or.inl ⟨a, two_firstOr_kval C hC (by omega) hne hH' hH⟩
  · refine Or.inr ⟨H, hH, hHcone, fun H' hH' => ?_⟩
    by_contra hne
    exact h2 ⟨H', hH', hne⟩

/-- **Through the end of Case A.**  Either `comb` holds, or the unique first-`∨` gate `H` (step
(3.3)) does *not* have both predecessors `∧`-reachable from `a`.  In the latter case there is no
`∧`-path from `x_a` to (at least) one predecessor of `H`, which is precisely the hypothesis with
which the paper opens Case B (“Otherwise there is no path from `x_i` to (w.l.o.g.) `I`”). -/
theorem comb_or_exactly_one_pred (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) {a : Fin n}
    (hreach : InCone C a.1 C.out) :
    (∃ i : Fin n, 2 ≤ Kval C i) ∨
      ∃ (H : ℕ) (hH : H < C.gates.length),
        FirstOr C a H ∧ InCone C (n + H) C.out ∧ (∀ H', FirstOr C a H' → H' = H) ∧
          ¬ (AndReach C a.1 (C.gates.get ⟨H, hH⟩).2.1 ∧
             AndReach C a.1 (C.gates.get ⟨H, hH⟩).2.2) := by
  rcases comb_or_unique_firstOr C hC hn hcomp hreach
      (not_andReach_out C hC hn hcomp a) with hcomb | ⟨H, hFH, hHcone, huniq⟩
  · exact Or.inl hcomb
  · obtain ⟨hH, hor, w, hw, hreads, hareach⟩ := hFH
    by_cases hboth : AndReach C a.1 (C.gates.get ⟨H, hH⟩).2.1 ∧
        AndReach C a.1 (C.gates.get ⟨H, hH⟩).2.2
    · exact Or.inl ⟨a, caseA_two_of_andReach_both C hC hn hcomp hH hor hHcone hboth.1 hboth.2⟩
    · exact Or.inr ⟨H, hH, ⟨hH, hor, w, hw, hreads, hareach⟩, hHcone, huniq, hboth⟩

/-- **The scheme applied to *any* essential input.**  For a `T_n^2`-circuit every input reaches the
output (`inCone_out_of_computes`), so steps (3.1)–(3.3) and the end of Case A apply to any input `a`.
In particular this gives `comb`, or the exact Case-B configuration at the singleton `H`. -/
theorem scheme_essential_input (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) (a : Fin n) :
    (∃ i : Fin n, 2 ≤ Kval C i) ∨
      ∃ (H : ℕ) (hH : H < C.gates.length),
        FirstOr C a H ∧ InCone C (n + H) C.out ∧ (∀ H', FirstOr C a H' → H' = H) ∧
          ¬ (AndReach C a.1 (C.gates.get ⟨H, hH⟩).2.1 ∧
             AndReach C a.1 (C.gates.get ⟨H, hH⟩).2.2) :=
  comb_or_exactly_one_pred C hC hn hcomp (inCone_out_of_computes C hC hn hcomp a)


/-! ### Entering Case B: the missing `∧`-path gives a missing path

Under the uniqueness hypothesis of step (3.3) the paper writes “Otherwise there is no path from
`x_i` to (w.l.o.g.) `I`”.  That sentence is a real deduction, made formal here: if the predecessor
`I` of the unique first-`∨` gate `H` is *not* `∧`-reachable from `a`, then conversely every wire
strictly before `H` on an `a`-path is `∧`-reachable, so `I` is not reachable from `a` at all. -/

/-- **Everything before the unique first-`∨` gate is `∧`-reachable.**  If `H` is the unique element
of Wegener's set `S` and `v < n + H` is reachable from `a`, then `v` is `∧`-reachable from `a`:
the first `∨`-gate on an `a`-path would be fed by an `∧`-reachable wire, hence lie in `S`, hence be
`H` — impossible strictly before `H`. -/
theorem andReach_of_inCone_lt (C : BCirc n) (hC : C.WF) {a : Fin n} {H : ℕ}
    (huniq : ∀ H', FirstOr C a H' → H' = H) :
    ∀ {v : ℕ}, InCone C a.1 v → v < n + H → AndReach C a.1 v := by
  intro v hc
  induction hc with
  | input => intro _; exact AndReach.refl _
  | @arg1 g hg h ih =>
    intro hv
    have harglt : (C.gates.get ⟨g, hg⟩).2.1 < n + H := by
      have := (hC.1 g hg).1; omega
    have har := ih harglt
    rcases hor : (C.gates.get ⟨g, hg⟩).1 with _ | _
    · exact AndReach.and1 hg hor har
    · exfalso
      have hfirst : FirstOr C a g :=
        ⟨hg, hor, (C.gates.get ⟨g, hg⟩).2.1, by have := (hC.1 g hg).1; omega, Or.inl rfl, har⟩
      have := huniq g hfirst
      omega
  | @arg2 g hg h ih =>
    intro hv
    have harglt : (C.gates.get ⟨g, hg⟩).2.2 < n + H := by
      have := (hC.1 g hg).2; omega
    have har := ih harglt
    rcases hor : (C.gates.get ⟨g, hg⟩).1 with _ | _
    · exact AndReach.and2 hg hor har
    · exfalso
      have hfirst : FirstOr C a g :=
        ⟨hg, hor, (C.gates.get ⟨g, hg⟩).2.2, by have := (hC.1 g hg).2; omega, Or.inr rfl, har⟩
      have := huniq g hfirst
      omega

/-- **Wegener's “there is no path from `x_i` to `I`”.**  Under uniqueness of the first-`∨` gate `H`,
if a predecessor `I` of `H` is not `∧`-reachable from `a`, then `I` is not reachable from `a` at all.
This is exactly the hypothesis with which the paper opens Case B. -/
theorem not_inCone_of_not_andReach (C : BCirc n) (hC : C.WF) {a : Fin n} {H : ℕ}
    (hH : H < C.gates.length) (huniq : ∀ H', FirstOr C a H' → H' = H) :
    ¬ AndReach C a.1 (C.gates.get ⟨H, hH⟩).2.1 →
      ¬ InCone C a.1 (C.gates.get ⟨H, hH⟩).2.1 := by
  intro hnr hc
  exact hnr (andReach_of_inCone_lt C hC huniq hc (by have := (hC.1 H hH).1; omega))


/-- **Case A in the paper's exact form.**  If `H` is the unique first-`∨` gate and *paths* (not just
`∧`-paths) exist from `x_a` to both predecessors `I, J` of `H`, then `comb` holds.  Under uniqueness
every such path is an `∧`-path (`andReach_of_inCone_lt`), so this reduces to
`caseA_two_of_andReach_both` — this is literally the paper's “If there are paths from `x_i` to `I`
and from `x_i` to `J`”. -/
theorem caseA_two_of_inCone_both (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) {a : Fin n}
    {H : ℕ} (hH : H < C.gates.length) (hHor : (C.gates.get ⟨H, hH⟩).1 = GateOp.or)
    (hHcone : InCone C (n + H) C.out)
    (huniq : ∀ H', FirstOr C a H' → H' = H)
    (hI : InCone C a.1 (C.gates.get ⟨H, hH⟩).2.1)
    (hJ : InCone C a.1 (C.gates.get ⟨H, hH⟩).2.2) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  have hI' : AndReach C a.1 (C.gates.get ⟨H, hH⟩).2.1 :=
    andReach_of_inCone_lt C hC huniq hI (by have := (hC.1 H hH).1; omega)
  have hJ' : AndReach C a.1 (C.gates.get ⟨H, hH⟩).2.2 :=
    andReach_of_inCone_lt C hC huniq hJ (by have := (hC.1 H hH).2; omega)
  exact ⟨a, caseA_two_of_andReach_both C hC hn hcomp hH hHor hHcone hI' hJ'⟩

/-- **Case A / Case B dichotomy in the paper's exact terms.**  At the unique first-`∨` gate `H`:
either paths from `x_a` reach *both* predecessors (Case A: `comb` follows), or `x_a` fails to reach
one predecessor (Case B's starting point, “there is no path from `x_i` to `I`”). -/
theorem caseA_or_caseB_entry (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) {a : Fin n}
    {H : ℕ} (hH : H < C.gates.length) (hHor : (C.gates.get ⟨H, hH⟩).1 = GateOp.or)
    (hHcone : InCone C (n + H) C.out)
    (huniq : ∀ H', FirstOr C a H' → H' = H) :
    (∃ i : Fin n, 2 ≤ Kval C i) ∨
      (¬ InCone C a.1 (C.gates.get ⟨H, hH⟩).2.1 ∨ ¬ InCone C a.1 (C.gates.get ⟨H, hH⟩).2.2) := by
  by_cases hI : InCone C a.1 (C.gates.get ⟨H, hH⟩).2.1
  · by_cases hJ : InCone C a.1 (C.gates.get ⟨H, hH⟩).2.2
    · exact Or.inl (caseA_two_of_inCone_both C hC hn hcomp hH hHor hHcone huniq hI hJ)
    · exact Or.inr (Or.inr hJ)
  · exact Or.inr (Or.inl hI)

/-- **Wegener's scheme through Case A/B, in the paper's own terms.**  For an essential input `a` of a
`T_n^2`-circuit (`n ≥ 3`), steps (3.1)–(3.3) produce either `comb`, or a unique first-`∨` gate `H`
(still useful); on that branch Case A (paths to both predecessors) gives `comb`, and otherwise `x_a`
misses one predecessor — the paper's Case B starting point. -/
theorem scheme_dichotomy (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) (a : Fin n) :
    (∃ i : Fin n, 2 ≤ Kval C i) ∨
      ∃ (H : ℕ) (hH : H < C.gates.length),
        (C.gates.get ⟨H, hH⟩).1 = GateOp.or ∧ InCone C (n + H) C.out ∧
          (∀ H', FirstOr C a H' → H' = H) ∧
          (¬ InCone C a.1 (C.gates.get ⟨H, hH⟩).2.1 ∨
           ¬ InCone C a.1 (C.gates.get ⟨H, hH⟩).2.2) := by
  rcases scheme_essential_input C hC hn hcomp a with
    hcomb | ⟨H, hH, hFirst, hcone, huniq, hnotboth⟩
  · exact Or.inl hcomb
  · obtain ⟨_, hHor, _, _⟩ := hFirst
    refine Or.inr ⟨H, hH, hHor, hcone, huniq, ?_⟩
    by_cases hcI : InCone C a.1 (C.gates.get ⟨H, hH⟩).2.1
    · by_cases hcJ : InCone C a.1 (C.gates.get ⟨H, hH⟩).2.2
      · exfalso
        exact hnotboth
          ⟨andReach_of_inCone_lt C hC huniq hcI (by have := (hC.1 H hH).1; omega),
           andReach_of_inCone_lt C hC huniq hcJ (by have := (hC.1 H hH).2; omega)⟩
      · exact Or.inr hcJ
    · exact Or.inl hcI


/-! ### Step (3.3.2): the sound separation engine for Wegener's Case B

The prior `caseB_semantic_contra2`/`hcut2_of_domination` engine required `hdom : ∀ w, InCone a w →
InCone w out → InCone J w`, which is **unsatisfiable** when `a` is essential (apply it at `w = a`:
it forces `InCone J a` although `J ≥ n`).  So that hypothesis can never be discharged, and those
lemmas are vacuous for the case they were meant to close.

Below is the correct (provable, non-vacuous) replacement used by Wegener's (3.3.2): the wire `J`
need only *separate* `x_i` from the output — no `x_i → out` path may avoid `J`.  We define the
avoiding reachability relation `InConeAvoid`, prove the corresponding independence engine
`beval_indep_of_sep`, derive the separation hypothesis from the Case-B structure
(`hsep_of_caseB`), and close the contradiction `caseB_contra_sep` (as in the paper: with `x_j = 0`
the wire `J` is `0`, so the output becomes independent of `x_i`). -/

/-- Reachability from `s` to `t` along a path that never passes through the gate wire `J`.  This is
`InCone` with an intermediate wire `J` forbidden: the constructors that produce a gate wire `n + g`
require `n + g ≠ J`.  A path that *reads* `J` as an argument is automatically excluded (it would
need to reach `J` first, which is forbidden). -/
inductive InConeAvoid {n : ℕ} (C : BCirc n) (J : ℕ) : ℕ → ℕ → Prop where
  | input (i : ℕ) : InConeAvoid C J i i
  | arg1 {i g} (hg : g < C.gates.length) (hne : n + g ≠ J)
      (h : InConeAvoid C J i (C.gates.get ⟨g, hg⟩).2.1) : InConeAvoid C J i (n + g)
  | arg2 {i g} (hg : g < C.gates.length) (hne : n + g ≠ J)
      (h : InConeAvoid C J i (C.gates.get ⟨g, hg⟩).2.2) : InConeAvoid C J i (n + g)

/-- An `InConeAvoid` path is in particular an `InCone` path. -/
theorem inCone_of_avoid {n : ℕ} {C : BCirc n} {J i v : ℕ} (h : InConeAvoid C J i v) :
    InCone C i v := by
  induction h with
  | input => exact InCone.input _
  | arg1 hg _ _ ih => exact InCone.arg1 hg ih
  | arg2 hg _ _ ih => exact InCone.arg2 hg ih

/-- An avoid-`J` path can end at `J` only if it started at `J` (`J ≥ n` then makes this impossible
for an input start). -/
theorem InConeAvoid_eq_of_target {n : ℕ} {C : BCirc n} {J : ℕ} {i : ℕ} :
    ∀ {v : ℕ}, InConeAvoid C J i v → v = J → i = J := by
  intro v h
  induction h with
  | input => intro hv; exact hv
  | arg1 hg hne _ _ => intro hv; exact absurd hv hne
  | arg2 hg hne _ _ => intro hv; exact absurd hv hne

/-- **Auxiliary: an avoid-`W` path reaching `H` through one of its arguments reaches the *other*
argument.**  Here `W`, `W'` are the two arguments of the `∨`-gate `H` (`W ≠ W'`), `W` is a gate wire
(`n ≤ W`), and the path avoids `W`.  If the path's final step into `H` uses the argument `arg` (one of
`W, W'`), then since it cannot target `W` (that would force the start `a` to equal `W ≥ n`), it must
target `W'`, giving `InCone a W'`. -/
theorem avoid_at_H {n : ℕ} {C : BCirc n} {a : Fin n} {H W W' : ℕ} (hH : H < C.gates.length)
    (hW : (C.gates.get ⟨H, hH⟩).2.1 = W ∨ (C.gates.get ⟨H, hH⟩).2.2 = W)
    (hW' : (C.gates.get ⟨H, hH⟩).2.1 = W' ∨ (C.gates.get ⟨H, hH⟩).2.2 = W')
    (hWW' : W ≠ W') (hWn : n ≤ W)
    {arg : ℕ} (hargIsArg : arg = (C.gates.get ⟨H, hH⟩).2.1 ∨ arg = (C.gates.get ⟨H, hH⟩).2.2)
    (h : InConeAvoid C W a.1 arg) :
    InCone C a.1 W' := by
  have hargW' : arg = W' := by
    rcases hargIsArg with h1 | h2
    · rw [h1]
      by_cases h1W' : (C.gates.get ⟨H, hH⟩).2.1 = W'
      · exact h1W'
      · rcases hW with hW1 | hW2
        · have haW : a.1 = W := InConeAvoid_eq_of_target h (h1.trans hW1); omega
        · rcases hW' with hW1' | hW2'
          · exact absurd hW1' h1W'
          · exact absurd (hWW' (hW2.symm.trans hW2')) (fun e => e)
    · rw [h2]
      by_cases h2W' : (C.gates.get ⟨H, hH⟩).2.2 = W'
      · exact h2W'
      · rcases hW with hW1 | hW2
        · rcases hW' with hW1' | hW2'
          · exact absurd (hWW' (hW1.symm.trans hW1')) (fun e => e)
          · exact absurd hW2' h2W'
        · have haW : a.1 = W := InConeAvoid_eq_of_target h (h2.trans hW2); omega
  rw [hargW'] at h
  exact inCone_of_avoid h

/-- **Structure of avoid-`W` paths under first-`∨` uniqueness.**  `H` is the unique first-`∨` gate of
`a`, its arguments are `W, W'` (`W ≠ W'`), and `W` is a gate wire.  Then any wire reachable from `a`
along a path that avoids `W` is either `∧`-reachable from `a`, or else the path reached `H` through
the other argument, so `W'` is reachable from `a`.  (Any `∨`-gate encountered before `H` would be a
second first-`∨` gate, contradicting uniqueness; any `∧`-gate preserves `∧`-reachability.) -/
theorem avoid_and_or_other {n : ℕ} (C : BCirc n) (hC : C.WF) {a : Fin n} {H W W' : ℕ}
    (hH : H < C.gates.length)
    (hor : (C.gates.get ⟨H, hH⟩).1 = GateOp.or)
    (hW : (C.gates.get ⟨H, hH⟩).2.1 = W ∨ (C.gates.get ⟨H, hH⟩).2.2 = W)
    (hW' : (C.gates.get ⟨H, hH⟩).2.1 = W' ∨ (C.gates.get ⟨H, hH⟩).2.2 = W')
    (hWW' : W ≠ W')
    (hWn : n ≤ W)
    (huniq : ∀ H', FirstOr C a H' → H' = H) :
    ∀ v, InConeAvoid C W a.1 v → AndReach C a.1 v ∨ InCone C a.1 W' := by
  intro v h
  induction h with
  | input => exact Or.inl (AndReach.refl _)
  | @arg1 g hg hne harg ih =>
    rcases ih with har | hcon
    · by_cases hgH : g = H
      · right
        exact avoid_at_H hH hW hW' hWW' hWn (Or.inl rfl) (hgH ▸ harg)
      · by_cases hop : (C.gates.get ⟨g, hg⟩).1 = GateOp.or
        · exfalso
          have hfirst : FirstOr C a g :=
            ⟨hg, hop, (C.gates.get ⟨g, hg⟩).2.1, by have := (hC.1 g hg).1; omega, Or.inl rfl, har⟩
          exact hgH (huniq g hfirst)
        · left
          rcases ho : (C.gates.get ⟨g, hg⟩).1 with _ | _
          · exact AndReach.and1 hg ho har
          · exact absurd ho hop
    · exact Or.inr hcon
  | @arg2 g hg hne harg ih =>
    rcases ih with har | hcon
    · by_cases hgH : g = H
      · right
        exact avoid_at_H hH hW hW' hWW' hWn (Or.inr rfl) (hgH ▸ harg)
      · by_cases hop : (C.gates.get ⟨g, hg⟩).1 = GateOp.or
        · exfalso
          have hfirst : FirstOr C a g :=
            ⟨hg, hop, (C.gates.get ⟨g, hg⟩).2.2, by have := (hC.1 g hg).2; omega, Or.inr rfl, har⟩
          exact hgH (huniq g hfirst)
        · left
          rcases ho : (C.gates.get ⟨g, hg⟩).1 with _ | _
          · exact AndReach.and2 hg ho har
          · exact absurd ho hop
    · exact Or.inr hcon

/-- **Separation-based cut independence (sound form).**  If the gate wire `J` separates input `a`
from the output (no `a → out` path avoids `J`), and two points agree off `a` and give `J` the same
value, then the circuit outputs agree.  Unlike `beval_indep_of_cut2`, the hypothesis is satisfiable
and is exactly what the Case-B structure provides. -/
theorem beval_indep_of_sep {n : ℕ} (C : BCirc n) (hC : C.WF)
    {a : Fin n} {J : ℕ}
    (hsep : ¬ InConeAvoid C J a.1 C.out)
    (x x' : Fin n → Bool) (hagree : ∀ j, j ≠ a → x j = x' j)
    (hJeq : BCirc.evW C x J = BCirc.evW C x' J) :
    BCirc.beval C x = BCirc.beval C x' := by
  have key : ∀ w, w < n + C.gates.length →
      ¬ InConeAvoid C J a.1 w → BCirc.evW C x w = BCirc.evW C x' w := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hwlen hnot
      by_cases hwn : w < n
      · rw [RSt.evW_input C hwn, RSt.evW_input C hwn]
        apply hagree
        intro heq
        have hwa : w = a.1 := congrArg Fin.val heq
        exact hnot (by rw [hwa]; exact InConeAvoid.input a.1)
      · push_neg at hwn
        by_cases hwJ : w = J
        · rw [hwJ]; exact hJeq
        · set g := w - n with hgdef
          have hgn : w = n + g := by omega
          have hgl : g < C.gates.length := by omega
          have hneJ : n + g ≠ J := by rw [← hgn]; exact hwJ
          rw [hgn, BCirc.evW_gate C hC x g hgl, BCirc.evW_gate C hC x' g hgl]
          congr 1
          · have hlt : (C.gates.get ⟨g, hgl⟩).2.1 < w := by rw [hgn]; exact (hC.1 g hgl).1
            have hlen : (C.gates.get ⟨g, hgl⟩).2.1 < n + C.gates.length := by
              have := (hC.1 g hgl).1; omega
            have hnot' : ¬ InConeAvoid C J a.1 (C.gates.get ⟨g, hgl⟩).2.1 := by
              intro hca; exact hnot (by rw [hgn]; exact InConeAvoid.arg1 hgl hneJ hca)
            exact ih _ hlt hlen hnot'
          · have hlt : (C.gates.get ⟨g, hgl⟩).2.2 < w := by rw [hgn]; exact (hC.1 g hgl).2
            have hlen : (C.gates.get ⟨g, hgl⟩).2.2 < n + C.gates.length := by
              have := (hC.1 g hgl).2; omega
            have hnot' : ¬ InConeAvoid C J a.1 (C.gates.get ⟨g, hgl⟩).2.2 := by
              intro hca; exact hnot (by rw [hgn]; exact InConeAvoid.arg2 hgl hneJ hca)
            exact ih _ hlt hlen hnot'
  exact key C.out hC.2 hsep

/-- **Step (3.3.2): the separation hypothesis from Case-B data.**  Suppose `H` is the unique
first-`∨` gate of `a`, its arguments are the reached wire `J` (with `n ≤ J`) and the *unreached* wire
`I` (`¬ InCone a I`), and `a` is essential (`¬ AndReach a out`).  Then no `a → out` path avoids `J`.
This is the structural core of Wegener's Case B (“all paths from `x_i` to the output pass through
`J`”). -/
theorem hsep_of_caseB {n : ℕ} (C : BCirc n) (hC : C.WF) {a : Fin n} {H J I : ℕ}
    (hH : H < C.gates.length)
    (hor : (C.gates.get ⟨H, hH⟩).1 = GateOp.or)
    (hJarg : (C.gates.get ⟨H, hH⟩).2.1 = J ∨ (C.gates.get ⟨H, hH⟩).2.2 = J)
    (hIarg : (C.gates.get ⟨H, hH⟩).2.1 = I ∨ (C.gates.get ⟨H, hH⟩).2.2 = I)
    (hJI : J ≠ I) (hJn : n ≤ J)
    (huniq : ∀ H', FirstOr C a H' → H' = H)
    (hnoout : ¬ AndReach C a.1 C.out)
    (hnoI : ¬ InCone C a.1 I) :
    ¬ InConeAvoid C J a.1 C.out := by
  intro h
  have := avoid_and_or_other (W := J) (W' := I) C hC hH hor hJarg hIarg hJI hJn huniq C.out h
  rcases this with har | hcon
  · exact hnoout har
  · exact hnoI hcon

/-- **Step (3.3.2) contradiction (sound form).**  If `J` separates input `a` from the output, `b ≠ a`
`∧`-reaches `J`, and the circuit computes `T_n^2`, then `False`: with `x_b = 0` the wire `J` is `0` at
every point, so by separation the output is independent of `x_a`; but `T_n^2` with `x_b = 0` still
depends on the remaining coordinates.  This is the paper's `res_J` independence contradiction; the
`hsep` hypothesis is discharged from the Case-B structure by `hsep_of_caseB`. -/
theorem caseB_contra_sep {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {a b : Fin n} (hab : a ≠ b) {J : ℕ}
    (hsep : ¬ InConeAvoid C J a.1 C.out)
    (hbJ : AndReach C b.1 J) :
    False := by
  obtain ⟨c, hca, hcb⟩ := exists_third hn hab
  let z : Fin n → Bool := fun j => decide (j = a ∨ j = c)
  let z' : Fin n → Bool := fun j => decide (j = c)
  have hagree : ∀ j, j ≠ a → z j = z' j := by
    intro j hj; simp only [z, z']
    by_cases hjc : j = c
    · rw [hjc]; simp
    · have hja : ¬ (j = a ∨ j = c) := by rintro (h|h); exact hj h; exact hjc h
      rw [decide_eq_false_iff_not.mpr hja, decide_eq_false_iff_not.mpr hjc]
  have hzb : z b = false := by
    simp only [z, decide_eq_false_iff_not]; rintro (h|h); exact hab h.symm; exact hcb h.symm
  have hzb' : z' b = false := by
    simp only [z', decide_eq_false_iff_not]; exact (fun h => hcb h.symm)
  have hJz : BCirc.evW C z J = false := andReach_gate_false C hC hbJ (by omega) z hzb
  have hJz' : BCirc.evW C z' J = false := andReach_gate_false C hC hbJ (by omega) z' hzb'
  have hJeq : BCirc.evW C z J = BCirc.evW C z' J := by rw [hJz, hJz']
  have hbev := beval_indep_of_sep C hC hsep z z' hagree hJeq
  have hwz : weight z = 2 := by
    apply weight_two z a c (fun h => hca h.symm)
    · simp [z]
    · simp [z]
    · intro j hja hjc; simp only [z, decide_eq_false_iff_not]; rintro (h|h); exact hja h; exact hjc h
  have hwz' : weight z' = 1 := by
    apply weight_one z' c
    · simp [z']
    · intro j hj; simp only [z', decide_eq_false_iff_not]; exact hj
  have e1 := hcomp z; have e2 := hcomp z'
  rw [show threshold n 2 z = true from threshold_two_true z (by rw [hwz])] at e1
  rw [show threshold n 2 z' = false from threshold_two_false z' (by rw [hwz']; norm_num)] at e2
  rw [hbev] at e1
  rw [e2] at e1
  exact Bool.noConfusion e1

/-- **Branch (3.3) closes.**  Suppose the scheme left us in the singleton case: `H` is the unique
first-`∨` gate of `a`, useful, with arguments `J` (reached) and `I` (unreached), `J ≥ n`, and the
paper's fact that `x_b` `∧`-reaches `J` (`hbJ`).  Then `comb` holds (in fact `False`, from
`hsep_of_caseB` and `caseB_contra_sep`). -/
theorem comb_of_caseB {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {a b : Fin n} (hab : a ≠ b)
    {H J I : ℕ} (hH : H < C.gates.length)
    (hor : (C.gates.get ⟨H, hH⟩).1 = GateOp.or)
    (hJarg : (C.gates.get ⟨H, hH⟩).2.1 = J ∨ (C.gates.get ⟨H, hH⟩).2.2 = J)
    (hIarg : (C.gates.get ⟨H, hH⟩).2.1 = I ∨ (C.gates.get ⟨H, hH⟩).2.2 = I)
    (hJI : J ≠ I) (hJn : n ≤ J)
    (huniq : ∀ H', FirstOr C a H' → H' = H)
    (hnoI : ¬ InCone C a.1 I)
    (hbJ : AndReach C b.1 J) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  have hnoout : ¬ AndReach C a.1 C.out := not_andReach_out C hC hn hcomp a
  have hsep : ¬ InConeAvoid C J a.1 C.out :=
    hsep_of_caseB C hC hH hor hJarg hIarg hJI hJn huniq hnoout hnoI
  exact absurd (caseB_contra_sep C hC hn hcomp hab hsep hbJ) (fun h => nomatch h)


/-- If gate `0` is `∧(a,b)` and `J` is `∧`-reachable from its output wire `n+0`, then `J` is
`∧`-reachable from input `b` (the second argument of gate `0`).  This is the formal version of
Wegener's "path from `x_j` via `G` to `J` consisting of `∧`-gates only": the path goes `b → G → J`.
-/
theorem andReach_b_of_andReach_gate0 {n : ℕ} (C : BCirc n) (_hC : C.WF) (hpos : 0 < C.gates.length)
    (hand : (C.gates.get ⟨0, hpos⟩).1 = GateOp.and)
    {b : Fin n} (hb : (C.gates.get ⟨0, hpos⟩).2.2 = b.1)
    {J : ℕ} (hJ : AndReach C (n + 0) J) :
    AndReach C b.1 J := by
  apply AndReach.trans _ hJ
  have hstep : AndReach C b.1 (n + 0) :=
    AndReach.and2 (C := C) (w := b.1) (g := 0) hpos hand (by rw [hb]; exact AndReach.refl _)
  exact hstep


/-- **Case-B predecessor is `∧`-reachable from `a`.**  Under uniqueness of the first-`∨` gate `H`,
a predecessor `J` of `H` that is reachable from `a` (`InCone a J`) is actually `∧`-reachable from
`a` (since `J < n + H`, `andReach_of_inCone_lt` applies).  This is the first step of Wegener's
“the paths from `x_i` to `J` are `∧`-only”. -/
theorem andReach_predecessor {n : ℕ} (C : BCirc n) (hC : C.WF) {a : Fin n} {H J : ℕ}
    (hH : H < C.gates.length)
    (hJarg : (C.gates.get ⟨H, hH⟩).2.1 = J ∨ (C.gates.get ⟨H, hH⟩).2.2 = J)
    (huniq : ∀ H', FirstOr C a H' → H' = H)
    (hreach : InCone C a.1 J) :
    AndReach C a.1 J := by
  apply andReach_of_inCone_lt C hC huniq hreach
  rcases hJarg with h | h <;> rw [← h]
  · exact hC.1 H hH |>.1
  · exact hC.1 H hH |>.2


/-- **`comb` modulo the paper's single remaining structural fact.**  Assume that for every
`T_m²`-circuit, running the scheme for the first argument `a` of gate `0 = ∧(a,b)`, whenever the
singleton Case-B branch occurs, the reached predecessor `J` is `∧`-reachable from `b` (Wegener's
"path from `x_j` via `G` to `J`").  Then `comb` holds, hence (via `yao_bound_assuming`) the whole
lower bound. -/
theorem comb_assuming_hbJ
    (hstruct : ∀ {m : ℕ} (C : BCirc m) (hC : C.WF) (hcomp : ∀ z, BCirc.beval C z = threshold m 2 z)
        (hm : 3 ≤ m) (hpos : 0 < C.gates.length),
        ∃ a b : Fin m, a ≠ b ∧
          ((C.gates.get ⟨0, hpos⟩).2.1 = a.1 ∧ (C.gates.get ⟨0, hpos⟩).2.2 = b.1 ∨
           (C.gates.get ⟨0, hpos⟩).2.1 = b.1 ∧ (C.gates.get ⟨0, hpos⟩).2.2 = a.1) ∧
          ((∃ i : Fin m, 2 ≤ Kval C i) ∨
            ∃ (H J I : ℕ) (hH : H < C.gates.length),
              (C.gates.get ⟨H, hH⟩).1 = GateOp.or ∧
              ((C.gates.get ⟨H, hH⟩).2.1 = J ∨ (C.gates.get ⟨H, hH⟩).2.2 = J) ∧
              ((C.gates.get ⟨H, hH⟩).2.1 = I ∨ (C.gates.get ⟨H, hH⟩).2.2 = I) ∧
              J ≠ I ∧ m ≤ J ∧ (∀ H', FirstOr C a H' → H' = H) ∧
              ¬ InCone C a.1 I ∧ AndReach C b.1 J)) :
    ∀ {m : ℕ} (C : BCirc m), C.WF → (∀ z, BCirc.beval C z = threshold m 2 z) → 3 ≤ m →
      ∃ i : Fin m, 2 ≤ Kval C i := by
  intro m C hC hcomp hm
  -- gate 0 exists (out >= n, so gates nonempty)
  have hout : m ≤ C.out := out_ge_n C hm hcomp
  have hpos : 0 < C.gates.length := by
    have := hC.2; omega
  obtain ⟨a, b, hab, hargs, hcomb | hcase⟩ := hstruct C hC hcomp hm hpos
  · exact hcomb
  · obtain ⟨H, J, I, hH, hor, hJarg, hIarg, hJI, hJn, huniq, hnoI, hbJ⟩ := hcase
    exact comb_of_caseB C hC hm hcomp hab hH hor hJarg hIarg hJI hJn huniq hnoI hbJ


/-- **`AndReach` from gate `0`'s output `n+0` gives `AndReach` from both its input arguments.**
If gate `0 = ∧(c,d)` (arguments the inputs `c.1, d.1`) and `J` is `∧`-reachable from `n+0`, then `J`
is `∧`-reachable from `c.1` and from `d.1`.  (Used to pass from the ∧-cone of gate `0`'s output to
the cone of `x_j`, i.e. Wegener's path through `G`.) -/
theorem andReach_of_gate0_both {n : ℕ} (C : BCirc n) (hpos : 0 < C.gates.length)
    (hand : (C.gates.get ⟨0, hpos⟩).1 = GateOp.and)
    {c d : Fin n}
    (hc : (C.gates.get ⟨0, hpos⟩).2.1 = c.1) (hd : (C.gates.get ⟨0, hpos⟩).2.2 = d.1)
    {J : ℕ} (hJ : AndReach C (n + 0) J) :
    AndReach C c.1 J ∧ AndReach C d.1 J := by
  have hc0 : AndReach C c.1 (n + 0) :=
    AndReach.and1 (C := C) (w := c.1) (g := 0) hpos hand (by rw [hc]; exact AndReach.refl _)
  have hd0 : AndReach C d.1 (n + 0) :=
    AndReach.and2 (C := C) (w := d.1) (g := 0) hpos hand (by rw [hd]; exact AndReach.refl _)
  exact ⟨AndReach.trans hc0 hJ, AndReach.trans hd0 hJ⟩


/-- **`comb` from the scheme plus the gate-`0` `∧`-cone fact.**  This is the concrete assembly:
if, for the first argument `a` of gate `0 = ∧(a,b)`, the scheme's residual Case B has the reached
predecessor `J` lying in the `∧`-cone of gate `0`'s output (`J ∈ AndReach(n+0)`), then `comb` holds
(the `AndReach b J` needed by `caseB_contra_sep` follows from `andReach_of_gate0_both`). -/
theorem comb_via_gate0_cone {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {a b : Fin n} (hab : a ≠ b) (hpos : 0 < C.gates.length)
    (hand : (C.gates.get ⟨0, hpos⟩).1 = GateOp.and)
    (ha : (C.gates.get ⟨0, hpos⟩).2.1 = a.1) (hb : (C.gates.get ⟨0, hpos⟩).2.2 = b.1)
    {H J I : ℕ} (hH : H < C.gates.length)
    (hor : (C.gates.get ⟨H, hH⟩).1 = GateOp.or)
    (hJarg : (C.gates.get ⟨H, hH⟩).2.1 = J ∨ (C.gates.get ⟨H, hH⟩).2.2 = J)
    (hIarg : (C.gates.get ⟨H, hH⟩).2.1 = I ∨ (C.gates.get ⟨H, hH⟩).2.2 = I)
    (hJI : J ≠ I) (hJn : n ≤ J)
    (huniq : ∀ H', FirstOr C a H' → H' = H)
    (hnoI : ¬ InCone C a.1 I)
    (hJcone : AndReach C (n + 0) J) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  have hbJ : AndReach C b.1 J := (andReach_of_gate0_both C hpos hand ha hb hJcone).2
  exact comb_of_caseB C hC hn hcomp hab hH hor hJarg hIarg hJI hJn huniq hnoI hbJ


/-! ### Closing Wegener's scheme: the `x_j` ∧-path via the least useful gate

`andReach_other_of_caseB` supplies the last structural fact of Wegener's proof (p.155): *“there is a
path from `x_j` via `G` to `J` consisting of `∧`-gates only”*.  Instead of the paper's informal
justification, we prove it from **usefulness** of the least useful gate `G` (which reducedness /
minimality provides): `G`'s output `n+G` reaches the circuit output, so a first-`∨` walk
(`exists_first_or_gen`) from `n+G` finds an `∨`-gate reading a wire `w'` that is `∧`-reachable from
both `n+G` and from `a`.  That gate is a first-`∨` gate of `a`, hence equals the unique `H`; `w'` is
therefore `J` (it cannot be the unreached `I`), and since `J` is `∧`-reachable from `n+G`, it is
`∧`-reachable from `b`.  This removes the last hypothesis of `comb_assuming_hbJ`/`comb_via_gate0_cone`.

`comb_of_least_useful` then assembles the whole scheme at the least useful gate: `∨` → `comb_or_useful`;
`∧` → `scheme_dichotomy` with Case A closed by `caseA_two_of_inCone_both` and Case B by
`andReach_other_of_caseB` + `comb_of_caseB`. -/

theorem andReach_to_inCone {n : ℕ} {C : BCirc n} {x w : ℕ} (h : AndReach C x w) :
    InCone C x w := by
  induction h with
  | refl => exact InCone.input _
  | and1 hg _ _ ih => exact InCone.arg1 hg ih
  | and2 hg _ _ ih => exact InCone.arg2 hg ih

/-- `AndReach` never decreases the wire index. -/
theorem AndReach.wire_le {n : ℕ} {C : BCirc n} (hC : C.WF) {x y : ℕ} (h : AndReach C x y) : x ≤ y := by
  induction h with
  | refl => exact le_refl _
  | and1 hg _ _ ih => have := (hC.1 _ hg).1; omega
  | and2 hg _ _ ih => have := (hC.1 _ hg).2; omega

theorem exists_first_or_gen {n : ℕ} (C : BCirc n) (hC : C.WF) {x : ℕ} {w : ℕ}
    (hreach : InCone C w C.out) (hareach : AndReach C x w)
    (hnoout : ¬ AndReach C x C.out) :
    ∃ (g : ℕ) (hg : g < C.gates.length), (C.gates.get ⟨g, hg⟩).1 = GateOp.or ∧
      ∃ w', w' < n + C.gates.length ∧
        ((C.gates.get ⟨g, hg⟩).2.1 = w' ∨ (C.gates.get ⟨g, hg⟩).2.2 = w') ∧ AndReach C x w' := by
  have main : ∀ d, ∀ w, C.out - w = d → InCone C w C.out → AndReach C x w →
      ∃ (g : ℕ) (hg : g < C.gates.length), (C.gates.get ⟨g, hg⟩).1 = GateOp.or ∧
        ∃ w', w' < n + C.gates.length ∧
          ((C.gates.get ⟨g, hg⟩).2.1 = w' ∨ (C.gates.get ⟨g, hg⟩).2.2 = w') ∧ AndReach C x w' := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro w _ hreach hareach
      by_cases hout : w = C.out
      · exact absurd (hout ▸ hareach) hnoout
      · obtain ⟨g, hg, hreads, hreach'⟩ := succ_gate hreach hout
        have hdle : n + g ≤ C.out := InCone.le hC hreach'
        have hgt : n + g > w := by
          rcases hreads with h | h <;> rw [← h]
          · exact (hC.1 g hg).1
          · exact (hC.1 g hg).2
        rcases hor : (C.gates.get ⟨g, hg⟩).1 with _ | _
        · have har' : AndReach C x (n + g) := by
            rcases hreads with h | h
            · exact AndReach.and1 hg hor (h ▸ hareach)
            · exact AndReach.and2 hg hor (h ▸ hareach)
          exact ih (C.out - (n + g)) (by omega) (n + g) rfl hreach' har'
        · refine ⟨g, hg, hor, ?_⟩
          rcases hreads with h | h
          · exact ⟨w, by have := (hC.1 g hg).1; omega, Or.inl h, hareach⟩
          · exact ⟨w, by have := (hC.1 g hg).2; omega, Or.inr h, hareach⟩
  exact main (C.out - w) w rfl hreach hareach

/-- The paper's `x_j` ∧-path, now also giving `n ≤ J`. -/
theorem andReach_other_of_caseB {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {g0 : ℕ} (hg0 : g0 < C.gates.length)
    (hand : (C.gates.get ⟨g0, hg0⟩).1 = GateOp.and)
    {a b : Fin n} (ha : (C.gates.get ⟨g0, hg0⟩).2.1 = a.1)
    (hb : (C.gates.get ⟨g0, hg0⟩).2.2 = b.1)
    (huse : Useful C g0)
    {H J I : ℕ} (hH : H < C.gates.length)
    (hJarg : (C.gates.get ⟨H, hH⟩).2.1 = J ∨ (C.gates.get ⟨H, hH⟩).2.2 = J)
    (hIarg : (C.gates.get ⟨H, hH⟩).2.1 = I ∨ (C.gates.get ⟨H, hH⟩).2.2 = I)
    (hJI : J ≠ I)
    (huniq : ∀ H', FirstOr C a H' → H' = H)
    (hnoI : ¬ InCone C a.1 I) :
    n ≤ J ∧ AndReach C b.1 J := by
  have ha0 : AndReach C a.1 (n + g0) :=
    ha ▸ AndReach.and1 (C := C) (w := (C.gates.get ⟨g0, hg0⟩).2.1) (g := g0) hg0 hand (AndReach.refl _)
  have hb0 : AndReach C b.1 (n + g0) :=
    hb ▸ AndReach.and2 (C := C) (w := (C.gates.get ⟨g0, hg0⟩).2.2) (g := g0) hg0 hand (AndReach.refl _)
  have hnoout_a : ¬ AndReach C a.1 C.out := not_andReach_out C hC hn hcomp a
  have hnoout0 : ¬ AndReach C (n + g0) C.out := by
    intro h; exact hnoout_a (AndReach.trans ha0 h)
  obtain ⟨g, hg, hor_g, w', hw'len, hreads', hreach0'⟩ :=
    exists_first_or_gen C hC (x := n + g0) (w := n + g0) huse (AndReach.refl (n + g0)) hnoout0
  have ha_w' : AndReach C a.1 w' := AndReach.trans ha0 hreach0'
  have hfirst : FirstOr C a g := ⟨hg, hor_g, w', hw'len, hreads', ha_w'⟩
  have hgH : g = H := huniq g hfirst
  subst hgH
  have hwJI : w' = J ∨ w' = I := by
    rcases hJarg with hj1 | hj2 <;> rcases hIarg with hi1 | hi2
    · exact absurd (hj1.symm.trans hi1) hJI
    · rcases hreads' with hr | hr
      · exact Or.inl (hr.symm.trans hj1)
      · exact Or.inr (hr.symm.trans hi2)
    · rcases hreads' with hr | hr
      · exact Or.inr (hr.symm.trans hi1)
      · exact Or.inl (hr.symm.trans hj2)
    · exact absurd (hj2.symm.trans hi2) hJI
  rcases hwJI with hwJ | hwI
  · rw [hwJ] at hreach0'
    have hge : n ≤ J := by have := AndReach.wire_le hC hreach0'; omega
    exact ⟨hge, AndReach.trans hb0 hreach0'⟩
  · exfalso; exact hnoI (andReach_to_inCone (AndReach.trans ha0 (hwI ▸ hreach0')))


/-- **`comb` for a "reduced" circuit**: a `T_n^2`-circuit (`n ≥ 3`) whose first gate `0` is useful and
reads two distinct input variables.  Either gate `0` is `∨` (then `comb_or_useful`), or it is `∧` on
distinct inputs `a, b` (then the scheme: `S` has one element `H`; Case A or Case B). -/
theorem comb_of_reduced {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    (hpos : 0 < C.gates.length) (huse : Useful C 0)
    {a b : Fin n} (hab : a ≠ b)
    (ha : (C.gates.get ⟨0, hpos⟩).2.1 = a.1) (hb : (C.gates.get ⟨0, hpos⟩).2.2 = b.1) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  rcases hor0 : (C.gates.get ⟨0, hpos⟩).1 with _ | _
  · -- AND gate 0
    rcases comb_or_unique_firstOr C hC hn hcomp
        (inCone_out_of_computes C hC hn hcomp a) (not_andReach_out C hC hn hcomp a) with
      hcomb | ⟨H, hFH, hcone, huniq⟩
    · exact hcomb
    · obtain ⟨hH, hHor, w, hw, hreads, hareach⟩ := hFH
      -- one argument (w) is ∧-reachable hence InCone from a
      have hwIn : InCone C a.1 w := andReach_to_inCone hareach
      -- w equals one of the two args
      by_cases hI1 : InCone C a.1 (C.gates.get ⟨H, hH⟩).2.1
      · by_cases hI2 : InCone C a.1 (C.gates.get ⟨H, hH⟩).2.2
        · exact caseA_two_of_inCone_both C hC hn hcomp hH hHor hcone huniq hI1 hI2
        · -- arg2 unreached ⇒ J = arg1
          have hJI : (C.gates.get ⟨H, hH⟩).2.1 ≠ (C.gates.get ⟨H, hH⟩).2.2 := by
            intro heq; rw [heq] at hI1; exact hI2 hI1
          obtain ⟨hJn, hbJ⟩ :=
            andReach_other_of_caseB C hC hn hcomp hpos hor0 ha hb huse hH
              (Or.inl rfl) (Or.inr rfl) hJI huniq hI2
          exact comb_of_caseB C hC hn hcomp hab hH hHor (Or.inl rfl) (Or.inr rfl)
            hJI hJn huniq hI2 hbJ
      · -- arg1 unreached
        have hI1' : ¬ InCone C a.1 (C.gates.get ⟨H, hH⟩).2.1 := hI1
        by_cases hI2 : InCone C a.1 (C.gates.get ⟨H, hH⟩).2.2
        · -- arg1 unreached ⇒ J = arg2
          have hJI : (C.gates.get ⟨H, hH⟩).2.1 ≠ (C.gates.get ⟨H, hH⟩).2.2 := by
            intro heq; rw [← heq] at hI2; exact hI1' hI2
          obtain ⟨hJn, hbJ⟩ :=
            andReach_other_of_caseB C hC hn hcomp hpos hor0 ha hb huse hH
              (Or.inr rfl) (Or.inl rfl) (Ne.symm hJI) huniq hI1'
          exact comb_of_caseB C hC hn hcomp hab hH hHor (Or.inr rfl) (Or.inl rfl)
            (Ne.symm hJI) hJn huniq hI1' hbJ
        · -- both args unreached: contradict FirstOr (w is a reachable argument)
          have hI2' : ¬ InCone C a.1 (C.gates.get ⟨H, hH⟩).2.2 := hI2
          apply absurd hwIn
          rcases hreads with h | h
          · rw [h] at hI1'; exact hI1'
          · rw [h] at hI2'; exact hI2'
  · -- OR gate 0
    exact comb_or_useful C hC hn hcomp hpos (by intro k hk; omega) hab hor0 ha hb


/-- **`comb` from the least useful gate on distinct inputs.** Let `g0` be the least useful gate
(every earlier gate is not useful), reading two distinct inputs `a, b`.  If `g0` is `∨` then
`comb_or_useful` gives `2 ≤ Kval a`; if `g0` is `∧` then Wegener's scheme at `a` runs, and the
previously missing `AndReach b J` is supplied by `andReach_other_of_caseB` (using usefulness of
`g0`). -/
theorem comb_of_least_useful {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {g0 : ℕ} (hg0 : g0 < C.gates.length)
    (hleast : ∀ k, k < g0 → ¬ Useful C k) (huse : Useful C g0)
    {a b : Fin n} (hab : a ≠ b)
    (ha : (C.gates.get ⟨g0, hg0⟩).2.1 = a.1) (hb : (C.gates.get ⟨g0, hg0⟩).2.2 = b.1) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  rcases hor0 : (C.gates.get ⟨g0, hg0⟩).1 with _ | _
  · -- AND gate
    rcases comb_or_unique_firstOr C hC hn hcomp
        (inCone_out_of_computes C hC hn hcomp a) (not_andReach_out C hC hn hcomp a) with
      hcomb | ⟨H, hFH, hcone, huniq⟩
    · exact hcomb
    · obtain ⟨hH, hHor, w, hw, hreads, hareach⟩ := hFH
      have hwIn : InCone C a.1 w := andReach_to_inCone hareach
      by_cases hI1 : InCone C a.1 (C.gates.get ⟨H, hH⟩).2.1
      · by_cases hI2 : InCone C a.1 (C.gates.get ⟨H, hH⟩).2.2
        · exact caseA_two_of_inCone_both C hC hn hcomp hH hHor hcone huniq hI1 hI2
        · have hJI : (C.gates.get ⟨H, hH⟩).2.1 ≠ (C.gates.get ⟨H, hH⟩).2.2 := by
            intro heq; rw [heq] at hI1; exact hI2 hI1
          obtain ⟨hJn, hbJ⟩ :=
            andReach_other_of_caseB C hC hn hcomp hg0 hor0 ha hb huse hH
              (Or.inl rfl) (Or.inr rfl) hJI huniq hI2
          exact comb_of_caseB C hC hn hcomp hab hH hHor (Or.inl rfl) (Or.inr rfl)
            hJI hJn huniq hI2 hbJ
      · have hI1' : ¬ InCone C a.1 (C.gates.get ⟨H, hH⟩).2.1 := hI1
        by_cases hI2 : InCone C a.1 (C.gates.get ⟨H, hH⟩).2.2
        · have hJI : (C.gates.get ⟨H, hH⟩).2.1 ≠ (C.gates.get ⟨H, hH⟩).2.2 := by
            intro heq; rw [← heq] at hI2; exact hI1' hI2
          obtain ⟨hJn, hbJ⟩ :=
            andReach_other_of_caseB C hC hn hcomp hg0 hor0 ha hb huse hH
              (Or.inr rfl) (Or.inl rfl) (Ne.symm hJI) huniq hI1'
          exact comb_of_caseB C hC hn hcomp hab hH hHor (Or.inr rfl) (Or.inl rfl)
            (Ne.symm hJI) hJn huniq hI1' hbJ
        · apply absurd hwIn
          rcases hreads with h | h
          · rw [h] at hI1'; exact hI1'
          · rw [h] at hI2; exact hI2
  · -- OR gate
    exact comb_or_useful C hC hn hcomp hg0 hleast hab hor0 ha hb

/-! ### The degenerate least-useful gate: equal arguments

The least useful gate can read the *same* variable twice.  For an `∨`-gate this is handled by
`comb_or_degenerate`: `∨(a,a) = a`, so `n+g0` is dead at `uPt a` yet useful, and a bad-`∨` gate
strictly after `g0` (`exists_badOr_gt`) together with `g0` itself gives `2 ≤ Kval C a`. -/

/-- **A bad-∨ strictly after a dead, useful wire.** If `w = n + k` is dead at `uPt a`, reaches the
output, and the output is live, then there is a bad-∨ gate `g` for `a` with `k < g` (strictly after
`k`). -/
theorem exists_badOr_gt {n : ℕ} (C : BCirc n) (hC : C.WF) (i : Fin n) {k : ℕ}
    (hwd : DeadAt C i (n + k)) (hc : InCone C (n + k) C.out) (hv : ¬ DeadAt C i C.out) :
    ∃ g : ℕ, ∃ hg : g < C.gates.length, k < g ∧ isBadOr C i (C.gates.get ⟨g, hg⟩) = true := by
  have main : ∀ v, InCone C (n + k) v → ¬ DeadAt C i v →
      ∃ g : ℕ, ∃ hg : g < C.gates.length, k < g ∧ isBadOr C i (C.gates.get ⟨g, hg⟩) = true := by
    intro v hc'
    induction hc' with
    | input => intro hv; exact absurd hwd hv
    | @arg1 g hg h ih =>
      intro hv
      by_cases hdead : DeadAt C i (C.gates.get ⟨g, hg⟩).2.1
      · have hgk : k < g := by
          have hle := InCone.le hC h
          have harglt := (hC.1 g hg).1
          omega
        exact ⟨g, hg, hgk, gate_dead_arg_isBad C hC i hg hv (Or.inl hdead)⟩
      · obtain ⟨gg, hgg, hkg, hbad⟩ := ih hdead
        exact ⟨gg, hgg, hkg, hbad⟩
    | @arg2 g hg h ih =>
      intro hv
      by_cases hdead : DeadAt C i (C.gates.get ⟨g, hg⟩).2.2
      · have hgk : k < g := by
          have hle := InCone.le hC h
          have harglt := (hC.1 g hg).2
          omega
        exact ⟨g, hg, hgk, gate_dead_arg_isBad C hC i hg hv (Or.inr hdead)⟩
      · obtain ⟨gg, hgg, hkg, hbad⟩ := ih hdead
        exact ⟨gg, hgg, hkg, hbad⟩
  exact main C.out hc hv

/-- **Degenerate OR least-useful gate.** If the least useful gate `g0` is `∨(a,a)`, then
`2 ≤ Kval C a`: gate `g0` reads the dead wire `a`, and (since `n+g0` is dead at `a` but useful) a
second bad-∨ gate exists strictly after `g0`. -/
theorem comb_or_degenerate {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {g0 : ℕ} (hg0 : g0 < C.gates.length) (huse : Useful C g0)
    {a : Fin n} (ha1 : (C.gates.get ⟨g0, hg0⟩).2.1 = a.1)
    (ha2 : (C.gates.get ⟨g0, hg0⟩).2.2 = a.1)
    (hor0 : (C.gates.get ⟨g0, hg0⟩).1 = GateOp.or) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  -- g0 is a bad-∨ for a (reads a directly).
  have hbad0 : isBadOr C a (C.gates.get ⟨g0, hg0⟩) = true := by
    rw [isBadOr_eq]; simp only [hor0, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    left; rw [ha1, Dset_input_eq_singleton]; simp
  -- n+g0 is dead at a (OR(a,a) = a).
  have hdeadn : DeadAt C a (n + g0) := by
    unfold DeadAt; rw [BCirc.evW_gate C hC (uPt a) g0 hg0, hor0, gapp_or]
    rw [ha1, ha2, RSt.evW_input C a.2]; simp [uPt]
  have hlive : ¬ DeadAt C a C.out := by
    unfold DeadAt; rw [out_live C hn hcomp a]; simp
  obtain ⟨g, hg, hkg, hbadg⟩ := exists_badOr_gt C hC a hdeadn huse hlive
  exact ⟨a, Kval_ge_two_of_two_pos C hC (by omega) a hg0 hg (by omega) hbad0 hbadg⟩

/-! ### Normal form: `comb` for circuits without "buffer" gates

A monotone `{∧,∨}`-circuit in which no gate reads the same wire twice is the natural normal form for
minimal circuits (`∧(a,a) = ∨(a,a) = a` gates are redundant).  For such circuits we obtain `comb`
*unconditionally*: the least useful gate exists (`Nat.find`), reads two distinct input variables
(`least_useful_args_inputs`, `AllDistinctArgs`), and `comb_of_least_useful` closes it. -/

/-- `C` has all gate arguments distinct (no "buffer" `∧(a,a)` / `∨(a,a)` gate). -/
def AllDistinctArgs {n : ℕ} (C : BCirc n) : Prop :=
  ∀ (g : ℕ) (hg : g < C.gates.length), (C.gates.get ⟨g, hg⟩).2.1 ≠ (C.gates.get ⟨g, hg⟩).2.2

/-- **`comb` for normal-form (`AllDistinctArgs`) circuits.**  In a circuit whose gates never read the
same wire twice, the least useful gate reads two distinct inputs (`least_useful_args_inputs`), so
`comb_of_least_useful` applies directly. -/
theorem comb_of_allDistinct {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) (hda : AllDistinctArgs C) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  obtain ⟨G, hGuse⟩ := exists_useful C hC hn hcomp
  -- least useful gate via well-ordering
  classical
  set P : ℕ → Prop := fun k => Useful C k with hP
  have hex : ∃ k, P k := ⟨G.val, hGuse⟩
  set g0 : ℕ := Nat.find hex with hg0def
  have hg0P : P g0 := Nat.find_spec hex
  -- g0 < len
  have hg0len : g0 < C.gates.length := by
    have hle : g0 ≤ G.val := Nat.find_min' hex (by rw [hP]; exact hGuse)
    omega
  have hleast : ∀ k, k < g0 → ¬ Useful C k := by
    intro k hk huse
    exact Nat.find_min hex hk (by rw [hP]; exact huse)
  -- arguments are inputs
  obtain ⟨hlt1, hlt2⟩ := least_useful_args_inputs C hC hg0len hleast hg0P
  -- distinct
  have hne : (C.gates.get ⟨g0, hg0len⟩).2.1 ≠ (C.gates.get ⟨g0, hg0len⟩).2.2 := hda g0 hg0len
  let a : Fin n := ⟨_, hlt1⟩
  let b : Fin n := ⟨_, hlt2⟩
  have hab : a ≠ b := by
    intro h; apply hne; rw [show (C.gates.get ⟨g0,hg0len⟩).2.1 = a.1 from rfl, show (C.gates.get ⟨g0,hg0len⟩).2.2 = b.1 from rfl, h]
  exact comb_of_least_useful C hC hn hcomp hg0len hleast hg0P hab rfl rfl

/-! ### Buffer-gate contraction (the `∧(a,a)` / `∨(a,a)` normal form)

A "buffer" gate whose two arguments are the same input `a` computes just `x_a`.  Minimal circuits
need never contain one, but restricted sub-circuits produced by the elimination method can.  The
`redirect` construction below reroutes every reader of a buffer output `n+k` to its input `a`; this
*preserves the function* (`redirect_evW`), *preserves well-formedness* (`redirect_WF`) and, because
`n+k` and `a` are both `false` exactly at `a`, *preserves every `Kval`*, while making gate `k`
useless (`redirect` leaves `k` with no readers).  This lets the buffer case of `comb` be reduced to
the buffer-free (`AllDistinctArgs`) normal form. -/
variable {n : ℕ}

def redirGates (C : BCirc n) (k : ℕ) (a : Fin n) : List (GateOp × ℕ × ℕ) :=
  C.gates.map (fun g => (g.1, if g.2.1 = n + k then a.1 else g.2.1,
                              if g.2.2 = n + k then a.1 else g.2.2))
def redirect (C : BCirc n) (k : ℕ) (a : Fin n) : BCirc n := { gates := redirGates C k a, out := C.out }

@[simp] theorem redirect_gates (C : BCirc n) (k : ℕ) (a : Fin n) :
    (redirect C k a).gates = redirGates C k a := rfl
@[simp] theorem redirect_out (C : BCirc n) (k : ℕ) (a : Fin n) :
    (redirect C k a).out = C.out := rfl

theorem redirect_length (C : BCirc n) (k : ℕ) (a : Fin n) :
    (redirect C k a).gates.length = C.gates.length := by
  simp only [redirect_gates]; unfold redirGates; rw [List.length_map]

theorem redirect_getElem (C : BCirc n) (k : ℕ) (a : Fin n) (j : ℕ) (hj : j < C.gates.length) :
    (redirect C k a).gates[j]'(by rw [redirect_length]; exact hj) =
      ((C.gates[j]'hj).1, if (C.gates[j]'hj).2.1 = n + k then a.1 else (C.gates[j]'hj).2.1,
                          if (C.gates[j]'hj).2.2 = n + k then a.1 else (C.gates[j]'hj).2.2) := by
  simp only [redirect_gates]; unfold redirGates; rw [List.getElem_map]

/-- The redirected argument, as a `get`-form using `getElem`'s canonical proof shape. -/
theorem redirect_get (C : BCirc n) (k : ℕ) (a : Fin n) (j : ℕ) (hj : j < C.gates.length) :
    (redirect C k a).gates.get ⟨j, by rw [redirect_length]; exact hj⟩ =
      ((C.gates.get ⟨j, hj⟩).1, if (C.gates.get ⟨j, hj⟩).2.1 = n + k then a.1 else (C.gates.get ⟨j, hj⟩).2.1,
                          if (C.gates.get ⟨j, hj⟩).2.2 = n + k then a.1 else (C.gates.get ⟨j, hj⟩).2.2) := by
  rw [List.get_eq_getElem, redirect_getElem, List.get_eq_getElem]

theorem redirect_WF (C : BCirc n) (hC : C.WF) (k : ℕ) (a : Fin n) : (redirect C k a).WF := by
  refine ⟨?_, ?_⟩
  · intro j hj
    have hj' : j < C.gates.length := by rw [redirect_length] at hj; exact hj
    rw [redirect_get C k a j hj']
    by_cases e1 : (C.gates.get ⟨j, hj'⟩).2.1 = n + k <;>
      by_cases e2 : (C.gates.get ⟨j, hj'⟩).2.2 = n + k <;>
      simp only [e1, e2, ite_true, ite_false] <;>
      (have := (hC.1 j hj').1; have := (hC.1 j hj').2; have := a.2; omega)
  · show C.out < n + (redirect C k a).gates.length
    rw [redirect_length]; exact hC.2

theorem buffer_val (C : BCirc n) (hC : C.WF) {k : ℕ} (hk : k < C.gates.length) {a : Fin n}
    (h1 : (C.gates.get ⟨k, hk⟩).2.1 = a.1) (h2 : (C.gates.get ⟨k, hk⟩).2.2 = a.1) (x : Fin n → Bool) :
    BCirc.evW C x (n + k) = x a := by
  rw [BCirc.evW_gate C hC x k hk, h1, h2]
  have hx : BCirc.evW C x a.1 = x a := RSt.evW_input C a.2
  rw [hx]
  cases ho : (C.gates.get ⟨k, hk⟩).1 <;> simp [ho, gapp]

theorem redirect_evW (C : BCirc n) (hC : C.WF) {k : ℕ} (hk : k < C.gates.length) {a : Fin n}
    (h1 : (C.gates.get ⟨k, hk⟩).2.1 = a.1) (h2 : (C.gates.get ⟨k, hk⟩).2.2 = a.1) (x : Fin n → Bool) :
    ∀ w, w < n + C.gates.length → BCirc.evW (redirect C k a) x w = BCirc.evW C x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hwn : w < n
    · rw [RSt.evW_input C hwn]
      rw [show BCirc.evW (redirect C k a) x w = x ⟨w, hwn⟩ from RSt.evW_input (redirect C k a) hwn]
    · push_neg at hwn
      obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
      have hj : j < C.gates.length := by omega
      have hj' : j < (redirect C k a).gates.length := by rw [redirect_length]; exact hj
      rw [BCirc.evW_gate (redirect C k a) (redirect_WF C hC k a) x j hj',
          BCirc.evW_gate C hC x j hj, redirect_get C k a j hj]
      have e1 : BCirc.evW (redirect C k a) x
          (if (C.gates.get ⟨j, hj⟩).2.1 = n + k then a.1 else (C.gates.get ⟨j, hj⟩).2.1)
          = BCirc.evW C x (C.gates.get ⟨j, hj⟩).2.1 := by
        split
        · rename_i heq
          rw [RSt.evW_input (redirect C k a) a.2, ← buffer_val C hC hk h1 h2 x, ← heq]
        · rename_i hne
          have hlt : (C.gates.get ⟨j, hj⟩).2.1 < n + j := by have := (hC.1 j hj).1; omega
          exact ih _ hlt (by have := (hC.1 j hj).1; omega)
      have e2 : BCirc.evW (redirect C k a) x
          (if (C.gates.get ⟨j, hj⟩).2.2 = n + k then a.1 else (C.gates.get ⟨j, hj⟩).2.2)
          = BCirc.evW C x (C.gates.get ⟨j, hj⟩).2.2 := by
        split
        · rename_i heq
          rw [RSt.evW_input (redirect C k a) a.2, ← buffer_val C hC hk h1 h2 x, ← heq]
        · rename_i hne
          have hlt : (C.gates.get ⟨j, hj⟩).2.2 < n + j := by have := (hC.1 j hj).2; omega
          exact ih _ hlt (by have := (hC.1 j hj).2; omega)
      rw [e1, e2]

/-! ### Buffer contraction preserves `Kval`

`redirect_isBadOr` and `redirect_Kval` show that rerouting a buffer gate's readers (whose output
`n+k` equals `x_a`) onto the input `a` leaves the bad-`∨` status of every gate — hence every
`Kval C i` — unchanged. -/
variable {n : ℕ}

/-- The redirected argument's value equals the original argument's value. -/
theorem redirect_arg_evW (C : BCirc n) (hC : C.WF) {k : ℕ} (hk : k < C.gates.length) {a : Fin n}
    (h1 : (C.gates.get ⟨k, hk⟩).2.1 = a.1) (h2 : (C.gates.get ⟨k, hk⟩).2.2 = a.1)
    (x : Fin n → Bool) (w : ℕ) (hw : w < n + C.gates.length) :
    BCirc.evW (redirect C k a) x (if w = n + k then a.1 else w) = BCirc.evW C x w := by
  by_cases hwk : w = n + k
  · rw [if_pos hwk, hwk]
    rw [show BCirc.evW (redirect C k a) x a.1 = x a from RSt.evW_input (redirect C k a) a.2]
    rw [buffer_val C hC hk h1 h2 x]
  · rw [if_neg hwk]; exact redirect_evW C hC hk h1 h2 x w hw

/-- Redirect preserves `isBadOr` (the bad-`∨` predicate). -/
theorem redirect_isBadOr (C : BCirc n) (hC : C.WF) {k : ℕ} (hk : k < C.gates.length) {a : Fin n}
    (h1 : (C.gates.get ⟨k, hk⟩).2.1 = a.1) (h2 : (C.gates.get ⟨k, hk⟩).2.2 = a.1)
    (i : Fin n) (g : GateOp × ℕ × ℕ) (hg : g ∈ C.gates) :
    isBadOr (redirect C k a) i
      (g.1, if g.2.1 = n + k then a.1 else g.2.1, if g.2.2 = n + k then a.1 else g.2.2)
      = isBadOr C i g := by
  obtain ⟨⟨j, hj⟩, hgj⟩ := List.get_of_mem hg
  subst hgj
  have hb1 : (C.gates.get ⟨j, hj⟩).2.1 < n + C.gates.length := by have := (hC.1 j hj).1; omega
  have hb2 : (C.gates.get ⟨j, hj⟩).2.2 < n + C.gates.length := by have := (hC.1 j hj).2; omega
  unfold isBadOr
  rw [redirect_arg_evW C hC hk h1 h2 (uPt i) (C.gates.get ⟨j, hj⟩).2.1 hb1,
      redirect_arg_evW C hC hk h1 h2 (uPt i) (C.gates.get ⟨j, hj⟩).2.2 hb2]

/-- **Redirect preserves `Kval`.**  Every gate's bad-`∨` status is unchanged (`redirect_isBadOr`),
and `redirect` maps the gate list elementwise, so the filtered counts agree. -/
theorem redirect_Kval (C : BCirc n) (hC : C.WF) (hn : 2 ≤ n) {k : ℕ} (hk : k < C.gates.length)
    {a : Fin n} (h1 : (C.gates.get ⟨k, hk⟩).2.1 = a.1) (h2 : (C.gates.get ⟨k, hk⟩).2.2 = a.1)
    (i : Fin n) :
    Kval (redirect C k a) i = Kval C i := by
  rw [Kval_eq_bad (redirect C k a) (redirect_WF C hC k a) hn i, Kval_eq_bad C hC hn i]
  have hgl : (redirect C k a).gates
      = C.gates.map (fun g => (g.1, if g.2.1 = n + k then a.1 else g.2.1,
          if g.2.2 = n + k then a.1 else g.2.2)) := rfl
  rw [hgl]
  have key : ∀ (L : List (GateOp × ℕ × ℕ)),
      (∀ g ∈ L, isBadOr (redirect C k a) i
        (g.1, if g.2.1 = n + k then a.1 else g.2.1, if g.2.2 = n + k then a.1 else g.2.2)
        = isBadOr C i g) →
      ((L.map (fun g => (g.1, if g.2.1 = n + k then a.1 else g.2.1,
          if g.2.2 = n + k then a.1 else g.2.2))).filter (isBadOr (redirect C k a) i)).length
      = (L.filter (isBadOr C i)).length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons g t ih =>
      intro hall
      rw [List.map_cons, List.filter_cons, List.filter_cons]
      have hstep := hall g List.mem_cons_self
      rw [hstep]
      have hrest : ∀ g' ∈ t, isBadOr (redirect C k a) i
          (g'.1, if g'.2.1 = n + k then a.1 else g'.2.1, if g'.2.2 = n + k then a.1 else g'.2.2)
          = isBadOr C i g' := fun g' hg' => hall g' (List.mem_cons_of_mem g hg')
      have ih' := ih hrest
      by_cases hb : isBadOr C i g <;>
        simp only [hb, Bool.false_eq_true, if_true, if_false, List.length_cons] <;> omega
  exact key C.gates (fun g hg => redirect_isBadOr C hC hk h1 h2 i g hg)

/-! ### Redirecting a buffer strictly advances the least useful gate

`redirect_inCone` shows rerouting can only *remove* paths (a redirect edge pointing at input `a.1`
is unreachable from any gate wire `s ≥ n`), and `redirect_buffer_useless` shows the buffer gate
itself becomes useless.  Hence redirecting a buffer never decreases usefulness and makes the buffer
itself useless — the engine that lets `comb` be proved by induction on the least useful gate index. -/
variable {n : ℕ}

theorem redirect_no_reader (C : BCirc n) (k : ℕ) (a : Fin n) (i : ℕ)
    (hi : i < (redirect C k a).gates.length) :
    ((redirect C k a).gates.get ⟨i, hi⟩).2.1 ≠ n + k ∧
    ((redirect C k a).gates.get ⟨i, hi⟩).2.2 ≠ n + k := by
  have hi' : i < C.gates.length := by rw [redirect_length] at hi; exact hi
  rw [redirect_get C k a i hi']
  simp only [Prod.fst, Prod.snd]
  constructor
  · by_cases e : (C.gates.get ⟨i, hi'⟩).2.1 = n + k
    · rw [if_pos e]; omega
    · rw [if_neg e]; omega
  · by_cases e : (C.gates.get ⟨i, hi'⟩).2.2 = n + k
    · rw [if_pos e]; omega
    · rw [if_neg e]; omega

theorem redirect_inCone {C : BCirc n} (hC : C.WF) (k : ℕ) (a : Fin n) {s : ℕ} (hs : n ≤ s) :
    ∀ v, InCone (redirect C k a) s v → InCone C s v := by
  intro v h
  induction h with
  | input => exact InCone.input _
  | @arg1 g hg hrec ih =>
    have hg' : g < C.gates.length := by rw [redirect_length] at hg; exact hg
    have key : ((redirect C k a).gates.get ⟨g, hg⟩).2.1
        = if (C.gates.get ⟨g, hg'⟩).2.1 = n + k then a.1 else (C.gates.get ⟨g, hg'⟩).2.1 := by
      rw [redirect_get C k a g hg']
    rw [key] at ih
    rw [redirect_get C k a g hg'] at hrec
    simp only [Prod.fst, Prod.snd] at hrec
    by_cases e : (C.gates.get ⟨g, hg'⟩).2.1 = n + k
    · rw [if_pos e] at hrec
      exact absurd (InCone.le (redirect_WF C hC k a) hrec) (by have := a.2; omega)
    · rw [if_neg e] at hrec ih
      exact InCone.arg1 hg' ih
  | @arg2 g hg hrec ih =>
    have hg' : g < C.gates.length := by rw [redirect_length] at hg; exact hg
    have key : ((redirect C k a).gates.get ⟨g, hg⟩).2.2
        = if (C.gates.get ⟨g, hg'⟩).2.2 = n + k then a.1 else (C.gates.get ⟨g, hg'⟩).2.2 := by
      rw [redirect_get C k a g hg']
    rw [key] at ih
    rw [redirect_get C k a g hg'] at hrec
    simp only [Prod.fst, Prod.snd] at hrec
    by_cases e : (C.gates.get ⟨g, hg'⟩).2.2 = n + k
    · rw [if_pos e] at hrec
      exact absurd (InCone.le (redirect_WF C hC k a) hrec) (by have := a.2; omega)
    · rw [if_neg e] at hrec ih
      exact InCone.arg2 hg' ih

theorem redirect_buffer_useless (C : BCirc n) (hC : C.WF) {k : ℕ} (hk : k < C.gates.length)
    {a : Fin n} (houtne : C.out ≠ n + k) :
    ¬ Useful (redirect C k a) k := by
  intro huse
  unfold Useful at huse
  have key : ∀ v, InCone (redirect C k a) (n + k) v → v = n + k := by
    intro v h
    induction h with
    | input => rfl
    | @arg1 g hg hrec ih =>
      -- hrec : InCone _ (n+k) (redirect arg1); ih gives arg1 = n+k; but then arg1 reads n+k contradiction
      have hnr := redirect_no_reader C k a g hg
      have heq : ((redirect C k a).gates.get ⟨g, hg⟩).2.1 = n + k := ih
      exact absurd heq hnr.1
    | @arg2 g hg hrec ih =>
      have hnr := redirect_no_reader C k a g hg
      have heq : ((redirect C k a).gates.get ⟨g, hg⟩).2.2 = n + k := ih
      exact absurd heq hnr.2
  have hout := key C.out huse
  exact houtne hout

/-! ### Completing Wegener's lower bound: `comb` is unconditional

`comb_all` proves `comb` (`∃ i, 2 ≤ Kval C i`) for **every** `T_n^2`-circuit, closing the last input
of `yao_bound_assuming`.  The proof is strong induction on the number of useful gates `ucount C`.
At the least useful gate `g0`: if its two arguments are distinct inputs, `comb_of_least_useful`
applies (Wegener's `I,J` scheme, with the `x_j`-path `andReach_other_of_caseB`).  If `g0` reads
`(a,a)` — a "buffer" gate — its readers are rerouted onto `a` by `redirect`: `redirect_evW` keeps
the function `T_n^2`, `redirect_Kval` keeps every `Kval`, and `ucount_redirect_lt` shows the useful
gate `g0` becomes useless, strictly shrinking `ucount`.  The induction hypothesis then supplies
`comb` for the redirected circuit, transferred back by `comb_of_redirect`.  `out_ne_buffer2` rules
out the buffer being the output gate. -/
open BCirc
variable {n : ℕ}

noncomputable def ucount (C : BCirc n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun g : Fin C.gates.length => Useful C g.val)).card

/-- index cast from redirect to C (same length). -/
def rcast (C : BCirc n) (k : ℕ) (a : Fin n) (g : Fin (redirect C k a).gates.length) : Fin C.gates.length :=
  ⟨g.val, by have h := g.isLt; simp only [redirect_length] at h; exact h⟩

theorem ucount_redirect_lt (C : BCirc n) (hC : C.WF) {k : ℕ} (hk : k < C.gates.length)
    {a : Fin n} (houtne : C.out ≠ n + k) (huseC : Useful C k) :
    ucount (redirect C k a) < ucount C := by
  classical
  unfold ucount
  set SC := Finset.univ.filter (fun g : Fin C.gates.length => Useful C g.val) with hSC
  set SR := Finset.univ.filter (fun g : Fin (redirect C k a).gates.length => Useful (redirect C k a) g.val) with hSR
  have hinj : ∀ g ∈ SR, rcast C k a g ∈ SC := by
    intro g hg
    simp only [hSR, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp only [hSC, Finset.mem_filter, Finset.mem_univ, true_and]
    exact redirect_inCone (C := C) (s := n + g.val) hC k a (Nat.le_add_left n g.val |>.trans_eq (Nat.add_comm ..)) C.out hg
  have hne_k : ∀ g ∈ SR, rcast C k a g ≠ ⟨k, hk⟩ := by
    intro g hg heq
    simp only [hSR, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have hgk : g.val = k := by simpa [rcast] using congrArg Fin.val heq
    exact redirect_buffer_useless C hC hk houtne (hgk ▸ hg)
  have hcard : SR.card ≤ (SC.erase ⟨k, hk⟩).card := by
    apply Finset.card_le_card_of_injOn (t := SC.erase ⟨k, hk⟩) (f := rcast C k a)
    · intro g hg
      simp only [Finset.coe_erase, Set.mem_setOf_eq, Finset.mem_coe]
      exact ⟨hinj g hg, hne_k g hg⟩
    · intro g1 _ g2 _ heq
      have : (rcast C k a g1).val = (rcast C k a g2).val := congrArg Fin.val heq
      exact Fin.ext (by simpa [rcast] using this)
  have hk_mem : (⟨k, hk⟩ : Fin C.gates.length) ∈ SC := by
    simp only [hSC, Finset.mem_filter, Finset.mem_univ, true_and]; exact huseC
  have herase : (SC.erase ⟨k, hk⟩).card = SC.card - 1 := Finset.card_erase_of_mem hk_mem
  have hpos : 0 < SC.card := Finset.card_pos.mpr ⟨_, hk_mem⟩
  omega




theorem out_ne_buffer2 {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z)
    {g0 : ℕ} (hg0 : g0 < C.gates.length) {a : Fin n}
    (ha1 : (C.gates.get ⟨g0, hg0⟩).2.1 = a.1) (ha2 : (C.gates.get ⟨g0, hg0⟩).2.2 = a.1) :
    C.out ≠ n + g0 := by
  intro ho
  let x0 : Fin n → Bool := fun j => decide (j = a)
  have h1 := hcomp x0
  have hL : BCirc.beval C x0 = true := by
    rw [show BCirc.beval C x0 = BCirc.evW C x0 C.out from rfl]
    rw [show C.out = n + g0 from ho]
    have hb := buffer_val C hC hg0 ha1 ha2 x0
    rw [hb]; simp [x0]
  have hR : threshold n 2 x0 = false := by
    apply threshold_two_false
    have : weight x0 = 1 := by
      unfold x0 weight
      rw [show (Finset.univ.filter (fun i : Fin n => decide (i = a) = true)) = {a} from by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, decide_eq_true_eq]]
      simp
    omega
  rw [hL, hR] at h1
  exact Bool.noConfusion h1

theorem comb_of_redirect {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    {k : ℕ} (hk : k < C.gates.length) {a : Fin n}
    (h1 : (C.gates.get ⟨k, hk⟩).2.1 = a.1) (h2 : (C.gates.get ⟨k, hk⟩).2.2 = a.1)
    (h : ∃ i : Fin n, 2 ≤ Kval (redirect C k a) i) :
    ∃ i : Fin n, 2 ≤ Kval C i := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by rw [← redirect_Kval C hC (by omega) hk h1 h2 i]; exact hi⟩

/-- **`comb` for every `T_n^2`-circuit (`n ≥ 3`), unconditionally**, by strong induction on the
number of useful gates. -/
theorem comb_all_aux : ∀ (m : ℕ), ∀ {n : ℕ} (C : BCirc n), C.WF → 3 ≤ n →
    (∀ z, BCirc.beval C z = threshold n 2 z) → ucount C ≤ m →
    ∃ i : Fin n, 2 ≤ Kval C i := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n C hC hn hcomp hm
    classical
    obtain ⟨G, hGuse⟩ := exists_useful C hC hn hcomp
    set P : ℕ → Prop := fun k => Useful C k with hPdef
    have hex : ∃ k, P k := ⟨G.val, hGuse⟩
    set g0 := Nat.find hex with hg0def
    have hg0P : P g0 := Nat.find_spec hex
    have hg0min : ∀ k, k < g0 → ¬ P k := fun k hk => Nat.find_min hex hk
    have hg0len : g0 < C.gates.length := by have := Nat.find_min' hex hGuse; omega
    obtain ⟨hlt1, hlt2⟩ := least_useful_args_inputs C hC hg0len hg0min hg0P
    by_cases hne : (C.gates.get ⟨g0, hg0len⟩).2.1 = (C.gates.get ⟨g0, hg0len⟩).2.2
    · -- buffer
      let a : Fin n := ⟨_, hlt1⟩
      have ha1 : (C.gates.get ⟨g0, hg0len⟩).2.1 = a.1 := rfl
      have ha2 : (C.gates.get ⟨g0, hg0len⟩).2.2 = a.1 := by rw [← hne]
      have houtne : C.out ≠ n + g0 := out_ne_buffer2 C hC hn hcomp hg0len ha1 ha2
      have hC' : (redirect C g0 a).WF := redirect_WF C hC g0 a
      have hcomp' : ∀ z, BCirc.beval (redirect C g0 a) z = threshold n 2 z := by
        intro z
        show BCirc.evW (redirect C g0 a) z (redirect C g0 a).out = threshold n 2 z
        rw [show (redirect C g0 a).out = C.out from rfl]
        rw [redirect_evW C hC hg0len ha1 ha2 z C.out hC.2]
        show BCirc.beval C z = threshold n 2 z
        exact hcomp z
      have hlt : ucount (redirect C g0 a) < ucount C :=
        ucount_redirect_lt C hC hg0len houtne (hg0P)
      have := ih (ucount (redirect C g0 a)) (by omega) (redirect C g0 a) hC' hn hcomp' (le_refl _)
      exact comb_of_redirect C hC hn hg0len ha1 ha2 this
    · -- distinct
      let a : Fin n := ⟨_, hlt1⟩
      let b : Fin n := ⟨_, hlt2⟩
      have hab : a ≠ b := by
        intro h; apply hne
        rw [show (C.gates.get ⟨g0,hg0len⟩).2.1 = a.1 from rfl,
            show (C.gates.get ⟨g0,hg0len⟩).2.2 = b.1 from rfl, h]
      exact comb_of_least_useful C hC hn hcomp hg0len hg0min hg0P hab rfl rfl

/-- **`comb` holds for every `T_n^2`-circuit**, the last missing input of `yao_bound_assuming`. -/
theorem comb_all {n : ℕ} (C : BCirc n) (hC : C.WF) (hn : 3 ≤ n)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) :
    ∃ i : Fin n, 2 ≤ Kval C i :=
  comb_all_aux (ucount C) C hC hn hcomp (le_refl _)


/-- **Wegener, Theorem 3.1(ii): `C∨(T_n^2) ≥ 2n − 4`.**  Every monotone `{∧,∨}`-circuit computing
`T_n^2` (`n ≥ 2`) uses at least `2n − 4` `∨`-gates.  This is `yao_bound_assuming` fed with the
unconditional combinatorial core `comb_all`. -/
theorem yao_bound (n : ℕ) (hn : 2 ≤ n) (C : BCirc n) (hC : C.WF)
    (hcomp : ∀ z, BCirc.beval C z = threshold n 2 z) :
    2 * n - 4 ≤ orCount C.gates :=
  yao_bound_assuming (fun C hC hcomp hn => comb_all C hC hn hcomp) n hn C hC hcomp

end RSt

end Yao
end ThreshMon


/-!
# Bridge: CSLib `Circuit` → flat `BCirc` model

Connects Yao's `comb_all` / `yao_bound` (proved on the flat wire model `BCirc`) with CSLib's
topologically-ordered `Circuit` model used in `ThreshMon.Theorem2`.

* `wireIdx`, `argW`, `lineGate`, `progGates`, `toBCirc`: the flattening maps;
* `beval_toBCirc`: `toBCirc` preserves semantics (`BCirc.beval = Circuit.eval`);
* `WF_toBCirc`: `toBCirc` is well-formed;
* `orCount_toBCirc`: the OR-gate count is preserved.

Then `horBound_of_cslib`: Yao's universal OR-gate bound for CSLib circuits computing `T_n^2`.
-/

open Cslib.Circuits
namespace ThreshMon
namespace Yao
open RSt

variable {n : ℕ}

/-- Flat wire index of a CSLib wire inside a `BCirc` with `n` inputs. -/
def wireIdx {gc : ℕ} : Wire n gc → ℕ
  | .input i => i.val
  | .gate g => n + g.val

/-- The two argument wires of a CSLib line. -/
def argW {gc : ℕ} (line : Line n gc) (k : Fin 2) : Wire n gc :=
  line.wires (Fin.cast (signature_arity line.op).symm k)

/-- The flat gate `(op, arg₀, arg₁)` of a CSLib line. -/
def lineGate {gc : ℕ} (line : Line n gc) : GateOp × ℕ × ℕ :=
  ⟨line.op, wireIdx (argW line 0), wireIdx (argW line 1)⟩

@[simp] theorem lineGate_fst {gc : ℕ} (line : Line n gc) : (lineGate line).1 = line.op := rfl
@[simp] theorem lineGate_snd1 {gc : ℕ} (line : Line n gc) :
    (lineGate line).2.1 = wireIdx (argW line 0) := rfl
@[simp] theorem lineGate_snd2 {gc : ℕ} (line : Line n gc) :
    (lineGate line).2.2 = wireIdx (argW line 1) := rfl

/-- Flatten a CSLib program into a gate list of `BCirc`. -/
def progGates {gc : ℕ} : Program n gc → List (GateOp × ℕ × ℕ)
  | .empty => []
  | .gate p line => progGates p ++ [lineGate line]

/-- Convert a single-output CSLib circuit to the flat `BCirc` model. -/
def toBCirc (c : Circuit n 1) : BCirc n :=
  ⟨progGates c.program, wireIdx (c.outputs 0)⟩

theorem progGates_length {gc : ℕ} (p : Program n gc) : (progGates p).length = gc := by
  induction p with
  | empty => rfl
  | gate p line ih => simp only [progGates, List.length_append, List.length_singleton, ih]

theorem toBCirc_len (c : Circuit n 1) : (toBCirc c).gates.length = c.size := by
  unfold toBCirc; exact progGates_length c.program

theorem progGates_fold_length {gc : ℕ} (p : Program n gc) (x : Fin n → Bool) :
    ((progGates p).foldl BCirc.step (BCirc.inputs x)).length = n + gc := by
  rw [BCirc.foldl_step_length, BCirc.inputs_length, progGates_length]

theorem wireIdx_lt {gc : ℕ} (w : Wire n gc) : wireIdx w < n + gc := by
  cases w with
  | input i => simp only [wireIdx]; omega
  | gate g => simp only [wireIdx]; omega

theorem argW_wireIdx_lt {gc : ℕ} (line : Line n gc) (k : Fin 2) : wireIdx (argW line k) < n + gc :=
  wireIdx_lt (argW line k)

@[simp] theorem wireIdx_castSucc {gc : ℕ} (w : Wire n gc) :
    wireIdx (w.castSucc : Wire n (gc+1)) = wireIdx w := by
  cases w <;> rfl

/-- Interpretation `interp` of a line is the `gapp` of its two argument values. -/
theorem line_eval_eq {gc : ℕ} (line : Line n gc) (x : Fin n → Bool) (gates : Fin gc → Bool) :
    line.eval interp x gates = gapp line.op
      (Wire.elim x gates (argW line 0)) (Wire.elim x gates (argW line 1)) := by
  unfold Line.eval argW
  cases hop : line.op with
  | and => rfl
  | or => rfl

/-- The flat value table equals the CSLib trace: semantic correctness of the flattening. -/
theorem fold_progGates_getD {gc : ℕ} (p : Program n gc) (x : Fin n → Bool) :
    ∀ w : Wire n gc,
      ((progGates p).foldl BCirc.step (BCirc.inputs x)).getD (wireIdx w) false =
        p.trace interp x w := by
  induction p with
  | empty =>
    intro w
    cases w with
    | input i =>
      show (BCirc.inputs x).getD i.val false = x i
      rw [BCirc.inputs_getD' i.isLt]
    | gate g => exact Fin.elim0 g
  | @gate gc p line ih =>
    intro w
    rw [progGates, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set A := (progGates p).foldl BCirc.step (BCirc.inputs x) with hA
    have hAlen : A.length = n + gc := progGates_fold_length p x
    have hstep : BCirc.step A (lineGate line) =
        A ++ [gapp (lineGate line).1 (A.getD (lineGate line).2.1 false)
                   (A.getD (lineGate line).2.2 false)] := rfl
    rw [hstep]
    cases w using Wire.lastCases with
    | last =>
      show (A ++ [gapp (lineGate line).1 (A.getD (lineGate line).2.1 false)
                   (A.getD (lineGate line).2.2 false)]).getD (n + gc) false = _
      rw [List.getD_append_right _ _ _ _ (le_of_eq hAlen), hAlen, Nat.sub_self]
      simp only [List.getD_cons_zero, lineGate_fst, lineGate_snd1, lineGate_snd2]
      rw [ih (argW line 0), ih (argW line 1)]
      show gapp line.op (p.trace interp x (argW line 0)) (p.trace interp x (argW line 1))
        = (Program.gate p line).trace interp x (Wire.gate (Fin.last gc))
      rw [show (Program.gate p line).trace interp x (Wire.gate (Fin.last gc))
            = (Program.gate p line).eval interp x (Fin.last gc) from rfl]
      rw [Program.eval_gate_last]
      rw [line_eval_eq]
      rfl
    | castSucc w =>
      show (A ++ [gapp (lineGate line).1 (A.getD (lineGate line).2.1 false)
                   (A.getD (lineGate line).2.2 false)]).getD (wireIdx w.castSucc) false = _
      rw [wireIdx_castSucc]
      rw [List.getD_append _ _ _ _ (by rw [hAlen]; exact wireIdx_lt w)]
      rw [ih w]
      exact (Program.trace_gate_castSucc p line interp x w).symm

/-- **Semantics:** the flat circuit evaluates to the CSLib circuit's evaluation. -/
theorem beval_toBCirc (c : Circuit n 1) (x : Fin n → Bool) :
    BCirc.beval (toBCirc c) x = c.eval interp x 0 := by
  unfold BCirc.beval toBCirc
  show ((progGates c.program).foldl BCirc.step (BCirc.inputs x)).getD (wireIdx (c.outputs 0)) false
    = c.eval interp x 0
  rw [fold_progGates_getD]
  rfl

/-- Well-formedness of an arbitrary flat gate list relative to `n` inputs. -/
def GWf (l : List (GateOp × ℕ × ℕ)) : Prop :=
  ∀ (g : ℕ) (hg : g < l.length), (l[g]'hg).2.1 < n + g ∧ (l[g]'hg).2.2 < n + g

theorem gwf_append (l : List (GateOp × ℕ × ℕ)) (g : GateOp × ℕ × ℕ)
    (hl : GWf (n := n) l) (hg1 : g.2.1 < n + l.length) (hg2 : g.2.2 < n + l.length) :
    GWf (n := n) (l ++ [g]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < l.length
  · rw [List.getElem_append_left (h := hlt)]
    exact hl i hlt
  · have hie : i = l.length := by omega
    subst hie
    rw [List.getElem_append_right (h₁ := le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hg1, hg2⟩

theorem progGates_gwf {gc : ℕ} (p : Program n gc) : GWf (n := n) (progGates p) := by
  induction p with
  | empty => intro g hg; simp [progGates] at hg
  | @gate gc p line ih =>
    rw [progGates]
    apply gwf_append
    · exact ih
    · rw [progGates_length]; exact argW_wireIdx_lt line 0
    · rw [progGates_length]; exact argW_wireIdx_lt line 1

/-- **Well-formedness bridge:** `toBCirc c` is well-formed. -/
theorem WF_toBCirc (c : Circuit n 1) : (toBCirc c).WF := by
  refine ⟨?_, ?_⟩
  · exact progGates_gwf c.program
  · rw [toBCirc_len]; exact wireIdx_lt (c.outputs 0)

/-- Count of OR-gates of a flat gate list appended by a single gate. -/
theorem orCount_append_single (l : List (GateOp × ℕ × ℕ)) (g : GateOp × ℕ × ℕ) :
    orCount (l ++ [g]) = orCount l + (if g.1 = GateOp.or then 1 else 0) := by
  unfold orCount
  rw [List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  by_cases h : g.1 = GateOp.or <;> simp [h]

/-- `programOpCount` unfolding at a single appended gate. -/
theorem programOpCount_gate {gc : ℕ} (pred : signature.Op → Bool)
    (p : Program n gc) (line : Line n gc) :
    programOpCount (σ := signature) pred (p.gate line) =
      programOpCount (σ := signature) pred p + (if pred line.op then 1 else 0) := rfl

/-- **OR-count bridge (program form).** -/
theorem orCount_progGates {gc : ℕ} (p : Program n gc) :
    orCount (progGates p) = programOpCount (σ := signature) isOr p := by
  induction p with
  | empty => rfl
  | @gate gc p line ih =>
    rw [progGates, orCount_append_single, ih]
    show programOpCount (σ := signature) isOr p + (if (lineGate line).1 = GateOp.or then 1 else 0)
      = programOpCount (σ := signature) isOr (p.gate line)
    rw [show programOpCount (σ := signature) isOr (p.gate line)
        = programOpCount (σ := signature) isOr p + (if isOr line.op then 1 else 0) from rfl]
    congr 1
    show (if (lineGate line).1 = GateOp.or then 1 else 0) = (if isOr line.op then 1 else 0)
    rw [show (lineGate line).1 = line.op from rfl]
    cases line.op <;> simp [isOr]

/-- **OR-count bridge (circuit form).** -/
theorem orCount_toBCirc (c : Circuit n 1) : orCount (toBCirc c).gates = circuitOpCount isOr c := by
  unfold toBCirc circuitOpCount
  rw [orCount_progGates]

/-- **Yao's universal OR-gate bound for CSLib circuits.**  Every `{∧,∨}`-circuit `c` computing
`T_n^2` (`n ≥ 2`) has at least `2n − 4` OR-gates.  This is `yao_bound` transported across the
flattening `toBCirc`. -/
theorem horBound_cslib (n : ℕ) (hn : 2 ≤ n) (c : Circuit n 1)
    (hc : c.Computes interp (single (threshold n 2))) :
    2 * n - 4 ≤ circuitOpCount isOr c := by
  have hcomp : ∀ z : Fin n → Bool, BCirc.beval (toBCirc c) z = threshold n 2 z := by
    intro z
    rw [beval_toBCirc]
    have := hc z
    simpa [Circuit.Computes, Circuit.eval, single] using congrFun this 0
  have hb := yao_bound n hn (toBCirc c) (WF_toBCirc c) hcomp
  rwa [orCount_toBCirc c] at hb

end Yao
end ThreshMon


/-! ### Depth-3 circuits (`∨∧∨`-circuits)

A circuit is *depth-3* when every input-to-output chain contains at most one `∧`-gate.  We
formalise this as a bound on the *AND-depth* `andDepth c`, the largest number of `∧`-gates on a
path from an input to the output of `c`, computed by the `depthInterpretation andCost` (each `∧`
adds `1`, each `∨` adds `0`).  This is exactly the paper's class of `∨∧∨`-circuits. -/

namespace ThreshMon
/-- Cost marking `∧`-gates: an `∧` advances the AND-depth by one, an `∨` by zero. -/
def andCost (op : signature.Op) : ℕ := match op with | GateOp.and => 1 | GateOp.or => 0

@[simp] theorem andCost_and : andCost GateOp.and = 1 := rfl
@[simp] theorem andCost_or : andCost GateOp.or = 0 := rfl

/-- The AND-depth of each gate of a program: the maximum number of `∧`-gates on any path from an
input to that gate. -/
noncomputable def andGateDepth {n gc : ℕ} (p : Program n gc) : Fin gc → ℕ :=
  p.eval (depthInterpretation andCost) (fun _ => 0)

/-- The AND-depth of a wire; input wires have AND-depth `0`. -/
noncomputable def andWireDepth {n gc : ℕ} (p : Program n gc) : Wire n gc → ℕ :=
  Wire.elim (fun _ => 0) (andGateDepth p)

@[simp] theorem andWireDepth_input {n gc : ℕ} (p : Program n gc) (i : Fin n) :
    andWireDepth p (Wire.input i) = 0 := rfl

@[simp] theorem andWireDepth_gate {n gc : ℕ} (p : Program n gc) (j : Fin gc) :
    andWireDepth p (Wire.gate j) = andGateDepth p j := rfl

/-- A `Fin.foldl` of `max` starting at `0` is `≤ d` when every entry is `≤ d`. -/
theorem foldl_max_le {m : ℕ} (g : Fin m → ℕ) (d : ℕ) (hg : ∀ i, g i ≤ d) :
    Fin.foldl m (fun acc i => max acc (g i)) 0 ≤ d := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    exact max_le (ih (fun i => g i.castSucc) (fun i => hg _)) (hg _)

/-- AND-depth of the last gate, unfolded as the argument `foldl`-max plus the gate's `andCost`. -/
theorem andGateDepth_gate_last_eq {n gc : ℕ} (p : Program n gc) (line : Line n gc) :
    andGateDepth (p.gate line) (Fin.last gc)
      = (Fin.foldl (signature.Arity line.op)
          (fun acc k => max acc (andWireDepth p (line.wires k))) 0) + andCost line.op := by
  rw [show andGateDepth (p.gate line) (Fin.last gc)
        = line.eval (depthInterpretation andCost) (fun _ => 0)
            (fun j => andWireDepth p (Wire.gate j))
      from Program.eval_gate_last _ _ _ _]
  unfold Line.eval depthInterpretation
  rfl

theorem andGateDepth_gate_castSucc {n gc : ℕ} (p : Program n gc) (line : Line n gc)
    (j : Fin gc) : andGateDepth (p.gate line) j.castSucc = andGateDepth p j :=
  Program.eval_gate_castSucc p line (depthInterpretation andCost) (fun _ => 0) j

@[simp] theorem andWireDepth_castSucc {n gc : ℕ} (p : Program n gc) (line : Line n gc)
    (w : Wire n gc) : andWireDepth (p.gate line) w.castSucc = andWireDepth p w := by
  cases w with
  | input i => rfl
  | gate j => exact andGateDepth_gate_castSucc p line j

/-- If all arguments of a gate have AND-depth `≤ d`, the gate's AND-depth is `≤ d + andCost op`. -/
theorem andGateDepth_gate_last_le {n gc : ℕ} (p : Program n gc) (line : Line n gc) (d : ℕ)
    (h : ∀ k, andWireDepth p (line.wires k) ≤ d) :
    andGateDepth (p.gate line) (Fin.last gc) ≤ d + andCost line.op := by
  rw [andGateDepth_gate_last_eq]
  have := foldl_max_le (fun k => andWireDepth p (line.wires k)) d h
  omega

/-- Master transfer: after `Program.append`, a tail wire has the AND-depth it would have with its
inputs valued at the AND-depths of the feeding wires. -/
theorem andWireDepth_append {n k g₁ g₂ : ℕ} (p : Program n g₁) (feed : Fin k → Wire n g₁)
    (q : Program k g₂) :
    ∀ w : Wire k g₂,
      andWireDepth (p.append feed q) (Program.appendedWire feed w)
        = q.trace (depthInterpretation andCost)
            (fun i => p.trace (depthInterpretation andCost) (fun _ => 0) (feed i)) w := by
  intro w
  show (p.append feed q).trace (depthInterpretation andCost) (fun _ => 0)
        (Program.appendedWire feed w)
      = q.trace (depthInterpretation andCost)
          (fun i => p.trace (depthInterpretation andCost) (fun _ => 0) (feed i)) w
  rw [Program.trace_append_appendedWire]

theorem andWireDepth_append_castAdd {n k g₁ g₂ : ℕ} (p : Program n g₁)
    (feed : Fin k → Wire n g₁) (q : Program k g₂) (w : Wire n g₁) :
    andWireDepth (p.append feed q) (w.castAdd g₂) = andWireDepth p w := by
  show (p.append feed q).trace (depthInterpretation andCost) (fun _ => 0) (w.castAdd g₂)
      = p.trace (depthInterpretation andCost) (fun _ => 0) w
  rw [Program.trace_append_castAdd]


/-- Build an `∨`-gate line from two wires. -/
def Line.or2 {n gc : ℕ} (w0 w1 : Wire n gc) : Line n gc :=
  ⟨GateOp.or, fun k => if (k : ℕ) = 0 then w0 else w1⟩

/-- Build an `∧`-gate line from two wires. -/
def Line.and2 {n gc : ℕ} (w0 w1 : Wire n gc) : Line n gc :=
  ⟨GateOp.and, fun k => if (k : ℕ) = 0 then w0 else w1⟩

/-- The AND-depth of an `∨`-gate is the max of its argument AND-depths (no `∧` added). -/
theorem andGateDepth_or {n gc : ℕ} (p : Program n gc) (w0 w1 : Wire n gc) :
    andGateDepth (p.gate (Line.or2 w0 w1)) (Fin.last gc)
      = max (andWireDepth p w0) (andWireDepth p w1) := by
  rw [show andGateDepth (p.gate (Line.or2 w0 w1)) (Fin.last gc)
        = (Line.or2 w0 w1).eval (depthInterpretation andCost) (fun _ => 0)
            (fun j => andWireDepth p (Wire.gate j))
      from Program.eval_gate_last _ _ _ _]
  unfold Line.or2 Line.eval depthInterpretation andCost
  show Fin.foldl 2 (fun acc k => max acc (andWireDepth p (if (k:ℕ)=0 then w0 else w1))) 0 + 0
      = max (andWireDepth p w0) (andWireDepth p w1)
  rw [show (2:ℕ) = 1+1 from rfl, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_zero]
  simp

/-- The AND-depth of an `∧`-gate is the max of its argument AND-depths plus one. -/
theorem andGateDepth_and {n gc : ℕ} (p : Program n gc) (w0 w1 : Wire n gc) :
    andGateDepth (p.gate (Line.and2 w0 w1)) (Fin.last gc)
      = max (andWireDepth p w0) (andWireDepth p w1) + 1 := by
  rw [show andGateDepth (p.gate (Line.and2 w0 w1)) (Fin.last gc)
        = (Line.and2 w0 w1).eval (depthInterpretation andCost) (fun _ => 0)
            (fun j => andWireDepth p (Wire.gate j))
      from Program.eval_gate_last _ _ _ _]
  unfold Line.and2 Line.eval depthInterpretation andCost
  show Fin.foldl 2 (fun acc k => max acc (andWireDepth p (if (k:ℕ)=0 then w0 else w1))) 0 + 1
      = max (andWireDepth p w0) (andWireDepth p w1) + 1
  rw [show (2:ℕ) = 1+1 from rfl, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_zero]
  simp

/-- The AND-depth of the single output of a one-output circuit. -/
noncomputable def andDepth {n : ℕ} (c : Circuit n 1) : ℕ :=
  andWireDepth c.program (c.outputs ⟨0, by omega⟩)

/-- A circuit is **depth-3** (a `∨∧∨`-circuit) when every input-to-output chain contains at most
one `∧`-gate, i.e. the AND-depth of the output is at most one. -/
def Depth3 {n : ℕ} (c : Circuit n 1) : Prop := andDepth c ≤ 1


/-! #### Explicit depth-3 `twoPrefix` construction

We build, by induction on `k`, an explicit program computing `(orPrefix (k+2), twoPrefix (k+2))` whose
OR-prefix wire has AND-depth `0` and two-prefix wire AND-depth `≤ 1` (so the construction is depth-3),
with `3(k+2)-4` gates.  This is the depth-3 upper-bound construction of Section 4. -/


variable {n : ℕ}

theorem trace_or2 {gc : ℕ} (p : Program n gc) (w0 w1 : Wire n gc) (x : Fin n → Bool) :
    (p.gate (Line.or2 w0 w1)).trace interp x (Wire.gate (Fin.last gc))
      = (p.trace interp x w0 || p.trace interp x w1) := by
  rw [Program.trace_gateWire, Program.gateFunction_gate_last]
  show interp GateOp.or _ = _
  simp only [interp, Line.or2]
  show (Wire.elim x (Program.eval p interp x) w0 || Wire.elim x (Program.eval p interp x) w1) = _
  rfl
theorem trace_and2 {gc : ℕ} (p : Program n gc) (w0 w1 : Wire n gc) (x : Fin n → Bool) :
    (p.gate (Line.and2 w0 w1)).trace interp x (Wire.gate (Fin.last gc))
      = (p.trace interp x w0 && p.trace interp x w1) := by
  rw [Program.trace_gateWire, Program.gateFunction_gate_last]
  show interp GateOp.and _ = _
  simp only [interp, Line.and2]
  show (Wire.elim x (Program.eval p interp x) w0 && Wire.elim x (Program.eval p interp x) w1) = _
  rfl

-- Cast helpers
theorem trace_castSucc {gc : ℕ} (p : Program n gc) (l : Line n gc) (x : Fin n → Bool) (w : Wire n gc) :
    (p.gate l).trace interp x w.castSucc = p.trace interp x w := Program.trace_gate_castSucc p l interp x w

-- And depth lemmas
theorem andWireDepth_or2 {gc : ℕ} (p : Program n gc) (w0 w1 : Wire n gc) :
    andWireDepth (p.gate (Line.or2 w0 w1)) (Wire.gate (Fin.last gc))
      = max (andWireDepth p w0) (andWireDepth p w1) := by
  show andGateDepth (p.gate (Line.or2 w0 w1)) (Fin.last gc) = _
  rw [show andGateDepth (p.gate (Line.or2 w0 w1)) (Fin.last gc)
        = (Line.or2 w0 w1).eval (depthInterpretation andCost) (fun _ => 0)
            (fun j => andWireDepth p (Wire.gate j)) from Program.eval_gate_last _ _ _ _]
  unfold Line.or2 Line.eval depthInterpretation andCost
  show Fin.foldl 2 (fun acc k => max acc (andWireDepth p (if (k:ℕ)=0 then w0 else w1))) 0 + 0 = _
  rw [show (2:ℕ) = 1+1 from rfl, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_zero]
  simp
theorem andWireDepth_and2 {gc : ℕ} (p : Program n gc) (w0 w1 : Wire n gc) :
    andWireDepth (p.gate (Line.and2 w0 w1)) (Wire.gate (Fin.last gc))
      = max (andWireDepth p w0) (andWireDepth p w1) + 1 := by
  show andGateDepth (p.gate (Line.and2 w0 w1)) (Fin.last gc) = _
  rw [show andGateDepth (p.gate (Line.and2 w0 w1)) (Fin.last gc)
        = (Line.and2 w0 w1).eval (depthInterpretation andCost) (fun _ => 0)
            (fun j => andWireDepth p (Wire.gate j)) from Program.eval_gate_last _ _ _ _]
  unfold Line.and2 Line.eval depthInterpretation andCost
  show Fin.foldl 2 (fun acc k => max acc (andWireDepth p (if (k:ℕ)=0 then w0 else w1))) 0 + 1 = _
  rw [show (2:ℕ) = 1+1 from rfl, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_zero]
  simp

theorem orPrefix_succ_alt {k : ℕ} (hk : k < n) (x : Fin n → Bool) :
    orPrefix (k+1) x = (orPrefix k x || x ⟨k, hk⟩) := by rw [orPrefix_succ hk]
theorem twoPrefix_succ_alt {k : ℕ} (hk : k < n) (x : Fin n → Bool) :
    twoPrefix (k+1) x = (twoPrefix k x || (orPrefix k x && x ⟨k, hk⟩)) := by rw [twoPrefix_succ hk]

def PrefInv (k : ℕ) (gc : ℕ) (p : Program n gc) (wor wtp : Wire n gc) : Prop :=
  (∀ x, p.trace interp x wor = orPrefix (k+2) x) ∧
  (∀ x, p.trace interp x wtp = twoPrefix (k+2) x) ∧
  andWireDepth p wor ≤ 0 ∧ andWireDepth p wtp ≤ 1 ∧ gc = 3*(k+2) - 4

/-- Extension step of the twoPrefix construction. -/
theorem pref_step (k : ℕ) (gc : ℕ) (p : Program n gc) (wor wtp : Wire n gc)
    (hk : k + 3 ≤ n) (hinv : PrefInv (n := n) k gc p wor wtp) :
    ∃ (gc' : ℕ) (p' : Program n gc') (wor' wtp' : Wire n gc'),
      PrefInv (n := n) (k+1) gc' p' wor' wtp' := by
  obtain ⟨hwor, hwtp, hd0, hd1, hgc⟩ := hinv
  have hk2 : k + 2 < n := by omega
  let ga : Line n gc := Line.or2 wor (Wire.input ⟨k+2, hk2⟩)
  let pA : Program n (gc+1) := p.gate ga
  let gb : Line n (gc+1) := Line.and2 (wor.castSucc) (Wire.input ⟨k+2, hk2⟩)
  let pB : Program n (gc+2) := pA.gate gb
  let gcc : Line n (gc+2) := Line.or2 (wtp.castSucc.castSucc) (Wire.gate (⟨gc+1, by omega⟩ : Fin (gc+2)))
  let pC : Program n (gc+3) := pB.gate gcc
  refine ⟨gc+3, pC, Wire.gate (⟨gc, by omega⟩ : Fin (gc+3)), Wire.gate (⟨gc+2, by omega⟩ : Fin (gc+3)), ?_, ?_, ?_, ?_, by omega⟩
  · intro x
    have eA : pC.trace interp x (Wire.gate (⟨gc, by omega⟩ : Fin (gc+3)))
        = pB.trace interp x (Wire.gate (⟨gc, by omega⟩ : Fin (gc+2))) := by
      simp only [pC]
      rw [show (Wire.gate (⟨gc, by omega⟩ : Fin (gc+3))) = (Wire.gate (⟨gc, by omega⟩ : Fin (gc+2))).castSucc from rfl,
          Program.trace_gate_castSucc]
    have eB : pB.trace interp x (Wire.gate (⟨gc, by omega⟩ : Fin (gc+2)))
        = pA.trace interp x (Wire.gate (⟨gc, by omega⟩ : Fin (gc+1))) := by
      simp only [pB]
      rw [show (Wire.gate (⟨gc, by omega⟩ : Fin (gc+2))) = (Wire.gate (⟨gc, by omega⟩ : Fin (gc+1))).castSucc from rfl,
          Program.trace_gate_castSucc]
    have eC : pA.trace interp x (Wire.gate (⟨gc, by omega⟩ : Fin (gc+1)))
        = (p.trace interp x wor || x ⟨k+2, hk2⟩) := by
      simp only [pA, ga]
      rw [show (⟨gc, by omega⟩ : Fin (gc+1)) = Fin.last gc from rfl, trace_or2]
      simp only [Program.trace_input]
    rw [eA, eB, eC, hwor x]
    have hkr : (k+2) + 1 = (k+1) + 2 := by omega
    rw [← hkr, orPrefix_succ_alt hk2]
  · intro x
    have eLast : pC.trace interp x (Wire.gate (⟨gc+2, by omega⟩ : Fin (gc+3)))
        = (pB.trace interp x wtp.castSucc.castSucc
            || pB.trace interp x (Wire.gate (⟨gc+1, by omega⟩ : Fin (gc+2)))) := by
      simp only [pC]
      rw [show (⟨gc+2, by omega⟩ : Fin (gc+3)) = Fin.last (gc+2) from rfl, trace_or2]
    have ewtp : pB.trace interp x wtp.castSucc.castSucc = p.trace interp x wtp := by
      simp only [pB, pA]
      rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
    have eand : pB.trace interp x (Wire.gate (⟨gc+1, by omega⟩ : Fin (gc+2)))
        = (p.trace interp x wor && x ⟨k+2, hk2⟩) := by
      have hlast : (Wire.gate (⟨gc+1, by omega⟩ : Fin (gc+2))) = (Wire.gate (Fin.last (gc+1)) : Wire n (gc+2)) := by rfl
      rw [hlast]
      simp only [pB]
      rw [trace_and2]
      simp only [Program.trace_input]
      rw [Program.trace_gate_castSucc]
    rw [eLast, ewtp, eand, hwor x, hwtp x]
    have hkr : (k+2) + 1 = (k+1) + 2 := by omega
    rw [← hkr, twoPrefix_succ_alt hk2]
  · -- wor' depth ≤ 0
    show andWireDepth pC (Wire.gate (⟨gc, by omega⟩ : Fin (gc+3))) ≤ 0
    have eA : andWireDepth pC (Wire.gate (⟨gc, by omega⟩ : Fin (gc+3)))
        = andWireDepth pB (Wire.gate (⟨gc, by omega⟩ : Fin (gc+2))) := by
      simp only [pC]
      rw [show (Wire.gate (⟨gc, by omega⟩ : Fin (gc+3))) = (Wire.gate (⟨gc, by omega⟩ : Fin (gc+2))).castSucc from rfl,
          andWireDepth_castSucc]
    have eB : andWireDepth pB (Wire.gate (⟨gc, by omega⟩ : Fin (gc+2)))
        = andWireDepth pA (Wire.gate (⟨gc, by omega⟩ : Fin (gc+1))) := by
      simp only [pB]
      rw [show (Wire.gate (⟨gc, by omega⟩ : Fin (gc+2))) = (Wire.gate (⟨gc, by omega⟩ : Fin (gc+1))).castSucc from rfl,
          andWireDepth_castSucc]
    have eC : andWireDepth pA (Wire.gate (⟨gc, by omega⟩ : Fin (gc+1)))
        = max (andWireDepth p wor) (andWireDepth p (Wire.input ⟨k+2,hk2⟩)) := by
      simp only [pA, ga]
      rw [show (⟨gc, by omega⟩ : Fin (gc+1)) = Fin.last gc from rfl, andWireDepth_or2]
    rw [eA, eB, eC, andWireDepth_input]
    omega
  · -- wtp' depth ≤ 1
    show andWireDepth pC (Wire.gate (⟨gc+2, by omega⟩ : Fin (gc+3))) ≤ 1
    have eLast : andWireDepth pC (Wire.gate (⟨gc+2, by omega⟩ : Fin (gc+3)))
        = max (andWireDepth pB wtp.castSucc.castSucc) (andWireDepth pB (Wire.gate (⟨gc+1, by omega⟩ : Fin (gc+2)))) := by
      simp only [pC]
      rw [show (⟨gc+2, by omega⟩ : Fin (gc+3)) = Fin.last (gc+2) from rfl, andWireDepth_or2]
    have ewtp : andWireDepth pB wtp.castSucc.castSucc = andWireDepth p wtp := by
      simp only [pB, pA]
      rw [andWireDepth_castSucc, andWireDepth_castSucc]
    have eand : andWireDepth pB (Wire.gate (⟨gc+1, by omega⟩ : Fin (gc+2)))
        = max (andWireDepth p wor) (andWireDepth p (Wire.input ⟨k+2,hk2⟩)) + 1 := by
      have hlast : (Wire.gate (⟨gc+1, by omega⟩ : Fin (gc+2))) = (Wire.gate (Fin.last (gc+1)) : Wire n (gc+2)) := by rfl
      rw [hlast]
      simp only [pB]
      rw [andWireDepth_and2, andWireDepth_castSucc, andWireDepth_input, andWireDepth_input]
    rw [eLast, ewtp, eand, andWireDepth_input]
    omega

theorem orPrefix_two (h : 2 ≤ n) (x : Fin n → Bool) :
    orPrefix 2 x = (x ⟨0, by omega⟩ || x ⟨1, by omega⟩) := by
  apply Bool.eq_iff_iff.mpr
  simp only [orPrefix, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hx⟩
    have hi2 : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
    rcases hi2 with h0 | h1
    · left; rw [show i = (⟨0, by omega⟩ : Fin n) from Fin.ext (by simpa using h0)] at hx; exact hx
    · right; rw [show i = (⟨1, by omega⟩ : Fin n) from Fin.ext (by simpa using h1)] at hx; exact hx
  · rintro (hx | hx)
    · exact ⟨⟨0, by omega⟩, by simp, hx⟩
    · exact ⟨⟨1, by omega⟩, by simp, hx⟩
theorem twoPrefix_two (h : 2 ≤ n) (x : Fin n → Bool) :
    twoPrefix 2 x = (x ⟨0, by omega⟩ && x ⟨1, by omega⟩) := by
  apply Bool.eq_iff_iff.mpr
  simp only [twoPrefix, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, hi, hj, hij, hxi, hxj⟩
    have hi2 : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
    have hj2 : j.val = 0 ∨ j.val = 1 := by have := j.isLt; omega
    rcases hi2 with h0 | h1 <;> rcases hj2 with k0 | k1
    · exfalso; apply hij
      rw [show i = (⟨0,by omega⟩:Fin n) from Fin.ext (by simpa using h0), show j = (⟨0,by omega⟩:Fin n) from Fin.ext (by simpa using k0)]
    · rw [show i = (⟨0,by omega⟩:Fin n) from Fin.ext (by simpa using h0)] at hxi
      rw [show j = (⟨1,by omega⟩:Fin n) from Fin.ext (by simpa using k1)] at hxj
      exact ⟨hxi, hxj⟩
    · rw [show i = (⟨1,by omega⟩:Fin n) from Fin.ext (by simpa using h1)] at hxi
      rw [show j = (⟨0,by omega⟩:Fin n) from Fin.ext (by simpa using k0)] at hxj
      exact ⟨hxj, hxi⟩
    · exfalso; apply hij
      rw [show i = (⟨1,by omega⟩:Fin n) from Fin.ext (by simpa using h1), show j = (⟨1,by omega⟩:Fin n) from Fin.ext (by simpa using k1)]
  · rintro ⟨h0, h1⟩
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, by simp, by simp, h0, h1⟩

theorem pref_base (h : 2 ≤ n) :
    ∃ (gc : ℕ) (p : Program n gc) (wor wtp : Wire n gc),
      (∀ x, p.trace interp x wor = orPrefix 2 x) ∧
      (∀ x, p.trace interp x wtp = twoPrefix 2 x) ∧
      andWireDepth p wor ≤ 0 ∧ andWireDepth p wtp ≤ 1 ∧ gc = 3*2 - 4 := by
  let l0 : Line n 0 := Line.or2 (Wire.input ⟨0, by omega⟩) (Wire.input ⟨1, by omega⟩)
  let p0 : Program n 1 := (Program.empty : Program n 0).gate l0
  let l1 : Line n 1 := Line.and2 (Wire.input ⟨0, by omega⟩) (Wire.input ⟨1, by omega⟩)
  let p1 : Program n 2 := p0.gate l1
  refine ⟨2, p1, Wire.gate ⟨0, by omega⟩, Wire.gate ⟨1, by omega⟩, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro x
    show p1.trace interp x (Wire.gate (⟨0, by omega⟩ : Fin 2)) = _
    simp only [p1]
    rw [show (Wire.gate (⟨0, by omega⟩ : Fin 2)) = (Wire.gate (⟨0, by omega⟩ : Fin 1)).castSucc from rfl,
        Program.trace_gate_castSucc]
    rw [show (⟨0, by omega⟩ : Fin 1) = Fin.last 0 from rfl, trace_or2]
    simp only [Program.trace_input]
    exact (orPrefix_two (n := n) h x).symm
  · intro x
    show p1.trace interp x (Wire.gate (⟨1, by omega⟩ : Fin 2)) = _
    rw [show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl, trace_and2]
    simp only [Program.trace_input]
    exact (twoPrefix_two (n := n) h x).symm
  · show andWireDepth p1 (Wire.gate (⟨0, by omega⟩ : Fin 2)) ≤ 0
    simp only [p1]
    rw [show (Wire.gate (⟨0, by omega⟩ : Fin 2)) = (Wire.gate (⟨0, by omega⟩ : Fin 1)).castSucc from rfl,
        andWireDepth_castSucc]
    rw [show (⟨0, by omega⟩ : Fin 1) = Fin.last 0 from rfl, andWireDepth_or2]
    simp
  · show andWireDepth p1 (Wire.gate (⟨1, by omega⟩ : Fin 2)) ≤ 1
    rw [show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl, andWireDepth_and2]
    simp


/-- The twoPrefix construction exists (with depth bookkeeping). -/
theorem exists_prefix_circuit (k : ℕ) (h : k + 2 ≤ n) :
    ∃ (gc : ℕ) (p : Program n gc) (wor wtp : Wire n gc), PrefInv (n := n) k gc p wor wtp := by
  induction k with
  | zero =>
    -- base: k=0, need 2 ≤ n
    have h2 : 2 ≤ n := by omega
    obtain ⟨gc, p, wor, wtp, hw, ht, hd0, hd1, hgc⟩ := pref_base (n := n) h2
    refine ⟨gc, p, wor, wtp, hw, ht, ?_, hd1, ?_⟩
    · -- hd0 : andWireDepth p wor ≤ 0; PrefInv wants ≤ 0; k+2 = 2
      simpa using hd0
    · simpa using hgc
  | succ k ih =>
    have h' : k + 2 ≤ n := by omega
    obtain ⟨gc, p, wor, wtp, hinv⟩ := ih h'
    have hk3 : k + 3 ≤ n := by omega
    exact pref_step k gc p wor wtp hk3 hinv



theorem depth3_twoPrefix {n : ℕ} (hn : 2 ≤ n) :
    ∃ (c : Circuit n 1), Depth3 c ∧
      c.Computes interp (single (threshold n 2)) ∧ c.size = 3*n - 4 := by
  obtain ⟨gc, p, wor, wtp, hwor, hwtp, hd0, hd1, hgc⟩ :=
    exists_prefix_circuit (n := n) (n - 2) (by omega)
  refine ⟨⟨p, fun _ => wtp⟩, ?_, ?_, ?_⟩
  · -- Depth3: andDepth = andWireDepth p (outputs 0) = andWireDepth p wtp ≤ 1
    show andDepth ⟨p, fun _ => wtp⟩ ≤ 1
    simp only [andDepth]
    exact hd1
  · -- computes T_n^2
    intro x
    funext i
    show p.trace interp x wtp = threshold n 2 x
    rw [hwtp x]
    -- twoPrefix ((n-2)+2) = twoPrefix n = threshold n 2
    have : (n - 2) + 2 = n := by omega
    rw [this, ← threshold_two_eq_twoPrefix]
  · -- size = 3n-4
    show gc = 3*n - 4
    rw [hgc]
    have : (n - 2) + 2 = n := by omega
    omega




/-! #### AND-depth composition (monotonicity and append transfer) -/

theorem foldl_max_mono {m : ℕ} (f g : Fin m → ℕ) (hf : ∀ i, f i ≤ g i) (init₁ init₂ : ℕ)
    (hi : init₁ ≤ init₂) :
    Fin.foldl m (fun acc i => max acc (f i)) init₁ ≤ Fin.foldl m (fun acc i => max acc (g i)) init₂ := by
  induction m generalizing init₁ init₂ with
  | zero => exact hi
  | succ k ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ]
    exact ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hf _) _ _ (max_le_max hi (hf 0))

theorem depthInterp_mono_op (op : signature.Op) (u v : Fin (signature.Arity op) → ℕ)
    (h : ∀ i, u i ≤ v i) :
    depthInterpretation andCost op u ≤ depthInterpretation andCost op v := by
  unfold depthInterpretation
  exact Nat.add_le_add_right (foldl_max_mono u v h 0 0 (le_refl 0)) _

theorem trace_depth_mono {k gc : ℕ} (q : ThreshMon.Program k gc) :
    ∀ (u v : Fin k → ℕ), (∀ i, u i ≤ v i) →
    ∀ (w : Wire k gc), q.trace (depthInterpretation andCost) u w ≤ q.trace (depthInterpretation andCost) v w := by
  induction q with
  | empty =>
    intro u v h w
    cases w with
    | input i => exact h i
    | gate g => exact g.elim0
  | @gate gc q line ih =>
    intro u v h w
    induction w using Wire.lastCases with
    | last =>
      rw [Program.trace_gateWire, Program.gateFunction_gate_last, Program.trace_gateWire, Program.gateFunction_gate_last]
      show depthInterpretation andCost line.op (fun j => q.trace _ u (line.wires j)) ≤
           depthInterpretation andCost line.op (fun j => q.trace _ v (line.wires j))
      exact depthInterp_mono_op line.op _ _ (fun j => ih u v h (line.wires j))
    | castSucc w => rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]; exact ih u v h w


/-- Composition transfer: composing a depth-bounded tail `q` after a program `p` whose feed wires
all have AND-depth `≤ a` gives outputs with AND-depth `≤ a + b`. -/
theorem andWireDepth_append_le {n k g₁ g₂ : ℕ} (p : ThreshMon.Program n g₁) (feed : Fin k → Wire n g₁)
    (q : ThreshMon.Program k g₂) (a b : ℕ)
    (hfeed : ∀ i, ThreshMon.andWireDepth p (feed i) ≤ a) :
    ∀ w : Wire k g₂,
      q.trace (depthInterpretation andCost) (fun _ => a) w ≤ a + b →
      ThreshMon.andWireDepth (p.append feed q) (Program.appendedWire feed w) ≤ a + b := by
  intro w hw
  rw [andWireDepth_append]
  refine (trace_depth_mono (gc := g₂) q (fun i => ThreshMon.andWireDepth p (feed i)) (fun _ => a) hfeed w).trans hw


/-! #### Pure-OR programs are depth-1 (AND-depth 0) -/

theorem foldl_max_eq_zero {m : ℕ} (g : Fin m → ℕ) (h : ∀ i, g i = 0) :
    Fin.foldl m (fun acc i => max acc (g i)) 0 = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    rw [ih (fun i => g i.castSucc) (fun i => h _), h (Fin.last k)]
    rfl

theorem andGateDepth_allOr {gc : ℕ} (p : Program n gc)
    (hall : ∀ (j : Fin gc), (p.lines j).op = GateOp.or) : ∀ j : Fin gc, andGateDepth p j = 0 := by
  induction p with
  | empty => intro j; exact j.elim0
  | @gate gc p line ih =>
    intro j
    have hall' : ∀ (j : Fin gc), (p.lines j).op = GateOp.or := by
      intro j
      have := hall j.castSucc
      rwa [Program.lines_gate_castSucc] at this
    have hop : line.op = GateOp.or := by
      have := hall (Fin.last gc); rwa [Program.lines_gate_last] at this
    induction j using Fin.lastCases with
    | last =>
      have hlast0 : andGateDepth (p.gate line) (Fin.last gc)
          = (line.depth (andWireDepth p) - 1) + andCost line.op := by
        unfold andGateDepth andWireDepth
        rw [Program.eval_gate_last]; unfold Line.depth Line.eval depthInterpretation; rfl
      rw [hlast0, hop, andCost_or]
      have hargs : ∀ k, andWireDepth p (line.wires k) = 0 := by
        intro k
        cases hw : line.wires k with
        | input i => rfl
        | gate g => exact ih hall' g
      have hd : line.depth (andWireDepth p) = 1 := by
        unfold Line.depth
        rw [foldl_max_eq_zero (fun k => andWireDepth p (line.wires k)) hargs]
      simp only [hd]
    | cast j' => rw [andGateDepth_gate_castSucc]; exact ih hall' j'


/-! #### AND-depth transfer through circuit composition -/

/-- Depth transfer through `Circuit.comp`: if every output of `c` has AND-depth `≤ a`, and `d`'s
output, computed with all its inputs at depth `a`, has AND-depth `≤ a + b`, then the composed
circuit's output has AND-depth `≤ a + b`. -/
theorem andWireDepth_comp_le (c : Circuit n m) (d : Circuit m 1) (a b : ℕ)
    (hc : ∀ o : Fin m, andWireDepth c.program (c.outputs o) ≤ a)
    (hd : d.program.trace (depthInterpretation andCost) (fun _ => a) (d.outputs ⟨0, by omega⟩) ≤ a + b) :
    andWireDepth (d.comp c).program ((d.comp c).outputs ⟨0, by omega⟩) ≤ a + b := by
  show andWireDepth (c.program.append c.outputs d.program)
    (Program.appendedWire c.outputs (d.outputs ⟨0, by omega⟩)) ≤ a + b
  rw [show (c.program.append c.outputs d.program)
        = (c.program.append c.outputs d.program) from rfl]
  apply andWireDepth_append_le c.program c.outputs d.program a b (fun i => hc i) (d.outputs ⟨0, by omega⟩)
  exact hd


/-! #### Disjunction of two depth-3 circuits -/

/-- OR of two single-output circuits (same inputs). -/
noncomputable def orTwoCirc {n : ℕ} (c1 c2 : Circuit n 1) : Circuit n 1 :=
  let pc := c1.program.append Wire.input c2.program
  let w1 := (c1.outputs ⟨0, by omega⟩).castAdd c2.size
  let w2 := Program.appendedWire Wire.input (c2.outputs ⟨0, by omega⟩)
  ⟨pc.gate (Line.or2 w1 w2), fun _ => Wire.gate (Fin.last (c1.size + c2.size))⟩

@[simp] theorem orTwoCirc_size {n : ℕ} (c1 c2 : Circuit n 1) :
    (orTwoCirc c1 c2).size = c1.size + c2.size + 1 := rfl

theorem orTwoCirc_computes {n : ℕ} {f g : (Fin n → Bool) → Bool} (c1 c2 : Circuit n 1)
    (h1 : c1.Computes interp (single f)) (h2 : c2.Computes interp (single g)) :
    (orTwoCirc c1 c2).Computes interp (single (fun x => f x || g x)) := by
  intro x
  funext o
  show (orTwoCirc c1 c2).eval interp x o = (f x || g x)
  have ho : o = (⟨0, by omega⟩ : Fin 1) := Fin.ext (by omega)
  rw [ho]
  show (orTwoCirc c1 c2).program.trace interp x ((orTwoCirc c1 c2).outputs ⟨0, by omega⟩) = _
  simp only [orTwoCirc]
  rw [trace_or2]
  rw [Program.trace_append_castAdd]
  rw [Program.trace_append_appendedWire]
  simp only [Program.trace_input]
  have hh1 := congrFun (h1 x) (⟨0, by omega⟩ : Fin 1)
  have hh2 := congrFun (h2 x) (⟨0, by omega⟩ : Fin 1)
  simp only [Circuit.eval, Function.comp_apply, single_apply] at hh1 hh2
  rw [show c1.program.trace interp x (c1.outputs ⟨0, by omega⟩) = f x from hh1,
      show c2.program.trace interp x (c2.outputs ⟨0, by omega⟩) = g x from hh2]

theorem orTwoCirc_depth3 {n : ℕ} (c1 c2 : Circuit n 1) (h1 : Depth3 c1) (h2 : Depth3 c2) :
    Depth3 (orTwoCirc c1 c2) := by
  show andDepth (orTwoCirc c1 c2) ≤ 1
  show andWireDepth (orTwoCirc c1 c2).program ((orTwoCirc c1 c2).outputs ⟨0, by omega⟩) ≤ 1
  simp only [orTwoCirc]
  rw [andWireDepth_or2]
  rw [show andWireDepth (c1.program.append Wire.input c2.program)
        ((c1.outputs ⟨0, by omega⟩).castAdd c2.size)
      = andWireDepth c1.program (c1.outputs ⟨0, by omega⟩) from andWireDepth_append_castAdd ..]
  rw [show andWireDepth (c1.program.append Wire.input c2.program)
        (Program.appendedWire Wire.input (c2.outputs ⟨0, by omega⟩))
      = andWireDepth c2.program (c2.outputs ⟨0, by omega⟩) from by
    rw [andWireDepth_append]
    have hinput : (fun i => c1.program.trace (depthInterpretation andCost) (fun x => 0) (Wire.input i))
        = (fun _ => 0) := by
      funext i; exact Program.trace_input c1.program (depthInterpretation andCost) (fun _ => 0) i
    rw [hinput]
    exact rfl]
  unfold Depth3 andDepth at h1 h2
  omega


/-! #### AND-depth is preserved under input relabeling -/

theorem andGateDepth_mapInputs {n n' gc : ℕ} (p : Program n gc) (f : Fin n → Fin n') :
    ∀ j : Fin gc, andGateDepth (p.mapInputs f) j = andGateDepth p j := by
  intro j
  unfold andGateDepth
  rw [Program.eval_mapInputs]
  congr 1

theorem andWireDepth_mapInputs {n n' gc : ℕ} (p : Program n gc) (f : Fin n → Fin n')
    (w : Wire n gc) :
    andWireDepth (p.mapInputs f) (w.mapInputs f) = andWireDepth p w := by
  cases w with
  | input i => rfl
  | gate g => exact andGateDepth_mapInputs p f g

theorem Depth3_mapInputs {n n' : ℕ} (c : Circuit n 1) (f : Fin n → Fin n') (h : Depth3 c) :
    Depth3 (c.mapInputs f) := by
  unfold Depth3 andDepth at *
  -- outputs of mapInputs: (c.outputs 0).mapInputs f
  show andWireDepth (c.program.mapInputs f) ((c.mapInputs f).outputs ⟨0, by omega⟩) ≤ 1
  show andWireDepth (c.program.mapInputs f) ((c.outputs ⟨0, by omega⟩).mapInputs f) ≤ 1
  rw [andWireDepth_mapInputs]
  exact h


/-! #### The depth-3 `gridFun` tail: `T_p^2(row) ∨ T_q^2(col)` -/

/-- Row part: `T_p^2` on the projected inputs, depth-3, size `3p-4`. -/
theorem depth3_rowCircuit (q : ℕ) (hp : 2 ≤ numRows n q) :
    ∃ c : Circuit (numRows n q + q) 1,
      Depth3 c ∧
      c.Computes interp (single (fun y => threshold (numRows n q) 2 (fun r => y (Fin.castAdd q r)))) ∧
      c.size = 3*(numRows n q) - 4 := by
  obtain ⟨c, hd3, hcomp, hsz⟩ := depth3_twoPrefix (n := numRows n q) hp
  refine ⟨c.mapInputs (Fin.castAdd q), Depth3_mapInputs c _ hd3, ?_, ?_⟩
  · intro y
    rw [Circuit.eval_mapInputs, hcomp]; rfl
  · rw [show (c.mapInputs (Fin.castAdd q)).size = c.size from rfl, hsz]

/-- Col part: `T_q^2` on the projected (shifted) inputs, depth-3. -/
theorem depth3_colCircuit (q : ℕ) (hq : 2 ≤ q) :
    ∃ c : Circuit (numRows n q + q) 1,
      Depth3 c ∧
      c.Computes interp (single (fun y => threshold q 2 (fun c' => y (Fin.natAdd (numRows n q) c')))) ∧
      c.size = 3*q - 4 := by
  obtain ⟨c, hd3, hcomp, hsz⟩ := depth3_twoPrefix (n := q) hq
  refine ⟨c.mapInputs (Fin.natAdd (numRows n q)), Depth3_mapInputs c _ hd3, ?_, ?_⟩
  · intro y
    rw [Circuit.eval_mapInputs, hcomp]; rfl
  · rw [show (c.mapInputs (Fin.natAdd (numRows n q))).size = c.size from rfl, hsz]

/-- The `gridFun` tail: `T_p^2(row) ∨ T_q^2(col)` as a depth-3 circuit. -/
theorem depth3_gridFun (q : ℕ) (hp : 2 ≤ numRows n q) (hq2 : 2 ≤ q) :
    ∃ c : Circuit (numRows n q + q) 1,
      Depth3 c ∧ c.Computes interp (single (gridFun (n := n) q)) ∧
      c.size = (3*(numRows n q) - 4) + (3*q - 4) + 1 := by
  obtain ⟨cp, hd3p, hcompp, hszp⟩ := depth3_rowCircuit (n := n) q hp
  obtain ⟨cq, hd3q, hcompq, hszq⟩ := depth3_colCircuit (n := n) q hq2
  refine ⟨orTwoCirc cp cq, orTwoCirc_depth3 cp cq hd3p hd3q, ?_, ?_⟩
  · -- computes gridFun = T_p^2(row) || T_q^2(col)
    have h := orTwoCirc_computes cp cq hcompp hcompq
    have hfuneq : (fun x => threshold (numRows n q) 2 (fun r => x (Fin.castAdd q r)) ||
          threshold q 2 (fun c' => x (Fin.natAdd (numRows n q) c'))) = gridFun (n := n) q := by
      funext x; rfl
    rw [hfuneq] at h
    exact h
  · rw [orTwoCirc_size, hszp, hszq]



/-! #### Section 4: depth-3 grid assembly (pure-OR grid vector + depth-3 tail) -/



/-! Reuse orList from grid1. -/

noncomputable def orList : (l : List (Fin n)) → l ≠ [] → Σ gc, Program n gc × Wire n gc
  | [], h => absurd rfl h
  | [i], _ => ⟨0, Program.empty, Wire.input i⟩
  | (i :: j :: rest), _ =>
      let r := orList (j :: rest) (by simp)
      let gc := r.1
      let p := r.2.1
      let w := r.2.2
      let feed : Fin 2 → Wire n gc := fun k => if (k:ℕ) = 0 then Wire.input i else w
      let tail : Program 2 1 := (Program.empty : Program 2 0).gate
        (Line.or2 (Wire.input ⟨0, by omega⟩) (Wire.input ⟨1, by omega⟩))
      ⟨gc + 1, p.append feed tail, Program.appendedWire feed (Wire.gate ⟨0, by omega⟩)⟩

theorem orList_size (l : List (Fin n)) :
    ∀ (hne : l ≠ []), (orList l hne).1 = l.length - 1 := by
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons i t ih =>
    intro hne
    cases t with
    | nil => rfl
    | cons j rest =>
      show (orList (i :: j :: rest) hne).1 = (i :: j :: rest).length - 1
      simp only [orList]; rw [ih (by simp)]; simp only [List.length_cons]; omega

theorem tail_or_sem (g : Fin 2 → Bool) :
    ((Program.empty : Program 2 0).gate
        (Line.or2 (Wire.input ⟨0, by omega⟩) (Wire.input ⟨1, by omega⟩))).trace
      interp g (Wire.gate ⟨0, by omega⟩) = (g 0 || g 1) := by
  rw [show (⟨0, by omega⟩ : Fin 1) = Fin.last 0 from rfl]
  rw [trace_or2, Program.trace_input, Program.trace_input]; rfl

theorem tail_or_zero :
    ((Program.empty : Program 2 0).gate
        (Line.or2 (Wire.input ⟨0, by omega⟩) (Wire.input ⟨1, by omega⟩))).trace
      (depthInterpretation andCost) (fun _ => 0) (Wire.gate ⟨0, by omega⟩) = 0 := by
  rw [show (⟨0, by omega⟩ : Fin 1) = Fin.last 0 from rfl]
  show andGateDepth _ (Fin.last 0) = 0
  rw [andGateDepth_or, andWireDepth_input, andWireDepth_input]; rfl

theorem orList_depth0 (l : List (Fin n)) :
    ∀ (hne : l ≠ []), andWireDepth (orList l hne).2.1 (orList l hne).2.2 = 0 := by
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons i t ih =>
    intro hne; cases t with
    | nil => rfl
    | cons j rest =>
      show andWireDepth (orList (i::j::rest) hne).2.1 (orList (i::j::rest) hne).2.2 = 0
      simp only [orList]; rw [andWireDepth_append]
      have hfeed : (fun (k : Fin 2) => Program.trace (orList (j::rest) (by simp)).2.1
            (depthInterpretation andCost) (fun _ => 0)
            (if (k:ℕ) = 0 then (Wire.input i : Wire n (orList (j::rest) (by simp)).1)
              else (orList (j::rest) (by simp)).2.2)) = (fun _ => 0) := by
        funext k; fin_cases k
        · show Program.trace _ _ _ (Wire.input i) = 0; rw [Program.trace_input]
        · exact ih (by simp)
      rw [hfeed]; exact tail_or_zero

theorem orList_computes (l : List (Fin n)) :
    ∀ (hne : l ≠ []), ∀ x, (orList l hne).2.1.trace interp x (orList l hne).2.2
        = decide (∃ i ∈ l, x i = true) := by
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons i t ih =>
    intro hne x; cases t with
    | nil =>
      show (Program.empty : Program n 0).trace interp x (Wire.input i) = _
      rw [Program.trace_input]
      rw [show x i = decide (x i = true) from by cases x i <;> rfl]
      apply decide_eq_decide.mpr
      constructor
      · intro h; exact ⟨i, by simp, h⟩
      · rintro ⟨k, hk, hx⟩; rw [show k = i from by simpa using hk] at hx; exact hx
    | cons j rest =>
      show (orList (i :: j :: rest) hne).2.1.trace interp x (orList (i :: j :: rest) hne).2.2 = _
      simp only [orList]; rw [Program.trace_append_appendedWire]
      have hfeed : (fun (k : Fin 2) => Program.trace (orList (j::rest) (by simp)).2.1 interp x
            (if (k:ℕ) = 0 then (Wire.input i : Wire n (orList (j::rest) (by simp)).1)
              else (orList (j::rest) (by simp)).2.2)) = (fun (k : Fin 2) => if (k:ℕ) = 0 then x i
              else Program.trace (orList (j::rest) (by simp)).2.1 interp x (orList (j::rest) (by simp)).2.2) := by
        funext k; fin_cases k
        · show Program.trace _ _ _ (Wire.input i) = _; rw [Program.trace_input]; rfl
        · rfl
      rw [hfeed]
      show ((Program.empty : Program 2 0).gate
        (Line.or2 (Wire.input ⟨0, by omega⟩) (Wire.input ⟨1, by omega⟩))).trace
        interp (fun (k : Fin 2) => if (k:ℕ) = 0 then x i
              else Program.trace (orList (j::rest) (by simp)).2.1 interp x (orList (j::rest) (by simp)).2.2)
        (Wire.gate ⟨0, (by omega : 0 < 1)⟩) = _
      rw [tail_or_sem]
      show (x i || Program.trace (orList (j::rest) (by simp)).2.1 interp x (orList (j::rest) (by simp)).2.2) = _
      rw [ih (by simp) x]
      apply Bool.eq_iff_iff.mpr
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; simp only [List.mem_cons]
      constructor
      · rintro (h | ⟨k, hk, hx⟩)
        · exact ⟨i, Or.inl rfl, h⟩
        · exact ⟨k, Or.inr hk, hx⟩
      · rintro ⟨k, (rfl | hk), hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨k, hk, hx⟩

/-! Now build single-output circuits for rowOr/colOr from orList over the variable sets. -/

/-- The list of variable indices in row `r`. -/
noncomputable def rowList (q : ℕ) (hq : 0 < q) (r : Fin (numRows n q)) : List (Fin n) :=
  (Finset.univ.filter (fun k : Fin n => k.val / q = r.val)).toList

theorem rowList_ne (q : ℕ) (hq : 0 < q) (r : Fin (numRows n q)) : rowList (n := n) q hq r ≠ [] := by
  unfold rowList
  rw [Ne, Finset.toList_eq_nil]
  intro h
  have hne : (Finset.univ.filter (fun k : Fin n => k.val / q = r.val)).Nonempty := by
    refine ⟨⟨r.val * q, row_nonempty q r.val hq r.isLt⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.mul_comm]; exact Nat.mul_div_right _ hq
  rw [h] at hne; simp at hne

theorem orList_rowList_computes (q : ℕ) (hq : 0 < q) (r : Fin (numRows n q)) :
    ∀ x, (orList (rowList (n := n) q hq r) (rowList_ne q hq r)).2.1.trace interp x
        (orList (rowList (n := n) q hq r) (rowList_ne q hq r)).2.2
      = rowOr (n := n) q hq x r := by
  intro x
  rw [orList_computes]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, rowOr_eq_true_iff]
  constructor
  · rintro ⟨i, hi, hx⟩
    refine ⟨i, ?_, hx⟩
    have := Finset.mem_toList.mp hi
    simpa using this
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, Finset.mem_toList.mpr (by simpa using hi), hx⟩



/-- The single-output circuit computing  (a pure-OR circuit). -/
noncomputable def rowCirc (q : ℕ) (hq : 0 < q) (r : Fin (numRows n q)) : Circuit n 1 :=
  ⟨(orList (rowList (n := n) q hq r) (rowList_ne q hq r)).2.1,
   fun _ => (orList (rowList (n := n) q hq r) (rowList_ne q hq r)).2.2⟩

theorem rowCirc_size (q : ℕ) (hq : 0 < q) (r : Fin (numRows n q)) :
    (rowCirc (n := n) q hq r).size
      = (Finset.univ.filter (fun k : Fin n => k.val / q = r.val)).card - 1 := by
  show (orList (rowList (n := n) q hq r) (rowList_ne q hq r)).1 = _
  rw [orList_size, show (rowList (n := n) q hq r).length
      = (Finset.univ.filter (fun k : Fin n => k.val / q = r.val)).card from Finset.length_toList _]

theorem rowCirc_computes (q : ℕ) (hq : 0 < q) (r : Fin (numRows n q)) :
    (rowCirc (n := n) q hq r).Computes interp (single (fun x => rowOr (n := n) q hq x r)) := by
  intro x; funext o
  show (orList (rowList q hq r) (rowList_ne q hq r)).2.1.trace interp x
      (orList (rowList q hq r) (rowList_ne q hq r)).2.2 = _
  exact orList_rowList_computes q hq r x

theorem rowCirc_depth0 (q : ℕ) (hq : 0 < q) (r : Fin (numRows n q)) :
    andWireDepth (rowCirc (n := n) q hq r).program ((rowCirc (n := n) q hq r).outputs ⟨0, by omega⟩) = 0 :=
  orList_depth0 _ _

/-- The list of variable indices in column . -/
noncomputable def colList (q : ℕ) (hq : 0 < q) (c : Fin q) : List (Fin n) :=
  (Finset.univ.filter (fun k : Fin n => k.val % q = c.val)).toList

theorem colList_ne (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) (c : Fin q) : colList (n := n) q hq c ≠ [] := by
  unfold colList
  rw [Ne, Finset.toList_eq_nil]
  intro h
  have hne : (Finset.univ.filter (fun k : Fin n => k.val % q = c.val)).Nonempty := by
    refine ⟨⟨c.val, by omega⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.mod_eq_of_lt c.isLt
  rw [h] at hne; simp at hne

theorem orList_colList_computes (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) (c : Fin q) :
    ∀ x, (orList (colList (n := n) q hq c) (colList_ne q hq hqn c)).2.1.trace interp x
        (orList (colList (n := n) q hq c) (colList_ne q hq hqn c)).2.2
      = colOr (n := n) q hq x c := by
  intro x
  rw [orList_computes]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, colOr_eq_true_iff]
  constructor
  · rintro ⟨i, hi, hx⟩
    refine ⟨i, ?_, hx⟩
    have := Finset.mem_toList.mp hi
    simpa [colList] using this
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, Finset.mem_toList.mpr (by simpa using hi), hx⟩

noncomputable def colCirc (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) (c : Fin q) : Circuit n 1 :=
  ⟨(orList (colList (n := n) q hq c) (colList_ne q hq hqn c)).2.1,
   fun _ => (orList (colList (n := n) q hq c) (colList_ne q hq hqn c)).2.2⟩

theorem colCirc_size (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) (c : Fin q) :
    (colCirc (n := n) q hq hqn c).size
      = (Finset.univ.filter (fun k : Fin n => k.val % q = c.val)).card - 1 := by
  show (orList (colList (n := n) q hq c) (colList_ne q hq hqn c)).1 = _
  rw [orList_size, show (colList (n := n) q hq c).length
      = (Finset.univ.filter (fun k : Fin n => k.val % q = c.val)).card from Finset.length_toList _]

theorem colCirc_computes (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) (c : Fin q) :
    (colCirc (n := n) q hq hqn c).Computes interp (single (fun x => colOr (n := n) q hq x c)) := by
  intro x; funext o
  exact orList_colList_computes q hq hqn c x

theorem colCirc_depth0 (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) (c : Fin q) :
    andWireDepth (colCirc (n := n) q hq hqn c).program ((colCirc (n := n) q hq hqn c).outputs ⟨0, by omega⟩) = 0 :=
  orList_depth0 _ _


/-! #### Appending a finite family of single-output circuits -/

noncomputable def catCirc : (k : ℕ) → (Fin k → Circuit n 1) → Circuit n k
  | 0, _ => ⟨Program.empty, Fin.elim0⟩
  | k+1, c => (catCirc k (fun i => c i.castSucc)).append (c (Fin.last k))

theorem catCirc_eval (k : ℕ) (c : Fin k → Circuit n 1) (x : Fin n → Bool) :
    (catCirc k c).eval interp x = fun i => (c i).eval interp x ⟨0, by omega⟩ := by
  induction k with
  | zero => funext i; exact i.elim0
  | succ k ih =>
    funext i
    rw [catCirc, Circuit.eval_append]
    induction i using Fin.lastCases with
    | last =>
      rw [show Fin.last k = Fin.natAdd k (⟨0, by omega⟩ : Fin 1) from rfl, Fin.append_right]
    | cast j =>
      rw [show j.castSucc = Fin.castAdd 1 j from rfl, Fin.append_left]
      exact congrFun (ih (fun i => c i.castSucc)) j

theorem catCirc_size (k : ℕ) (c : Fin k → Circuit n 1) :
    (catCirc k c).size = ∑ i, (c i).size := by
  induction k with
  | zero => simp [catCirc]
  | succ k ih =>
    rw [catCirc, Circuit.size_append, ih, Fin.sum_univ_castSucc]

/-- Every output of a `catCirc` of pure-OR (depth-0) single-output circuits has AND-depth 0. -/
theorem catCirc_depth0 (k : ℕ) (c : Fin k → Circuit n 1)
    (h : ∀ i, andWireDepth (c i).program ((c i).outputs ⟨0, by omega⟩) = 0) :
    ∀ o : Fin k, andWireDepth (catCirc k c).program ((catCirc k c).outputs o) = 0 := by
  induction k with
  | zero => intro o; exact o.elim0
  | succ k ih =>
    intro o
    rw [catCirc]
    induction o using Fin.lastCases with
    | last =>
      simp only [Circuit.append, Function.comp_apply,
        show Fin.last k = Fin.natAdd k (⟨0, by omega⟩ : Fin 1) from rfl, Fin.append_right]
      show andWireDepth ((catCirc k (fun i => c i.castSucc)).program.append Wire.input (c (Fin.last k)).program)
          (Program.appendedWire Wire.input ((c (Fin.last k)).outputs ⟨0, by omega⟩)) = 0
      rw [andWireDepth_append]
      have hfeed : (fun i => (catCirc k (fun i => c i.castSucc)).program.trace
            (depthInterpretation andCost) (fun _ => 0) (Wire.input i)) = (fun _ => 0) := by
        funext i; rw [Program.trace_input]
      rw [hfeed]
      show (c (Fin.last k)).program.trace (depthInterpretation andCost) (fun _ => 0)
          ((c (Fin.last k)).outputs ⟨0, by omega⟩) = 0
      exact h (Fin.last k)
    | cast j =>
      simp only [Circuit.append, Function.comp_apply,
        show j.castSucc = Fin.castAdd 1 j from rfl, Fin.append_left]
      show andWireDepth ((catCirc k (fun i => c i.castSucc)).program.append Wire.input (c (Fin.last k)).program)
          (((catCirc k (fun i => c i.castSucc)).outputs j).castAdd (c (Fin.last k)).size) = 0
      rw [andWireDepth_append_castAdd]
      exact ih (fun i => c i.castSucc) (fun i => h _) j




/-! #### Exact-size grid vector circuit -/

noncomputable def gridFam (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) :
    Fin (numRows n q + q) → Circuit n 1 :=
  Fin.append (fun r => rowCirc (n := n) q hq r) (fun c => colCirc (n := n) q hq hqn c)

noncomputable def gridVecCirc (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) : Circuit n (numRows n q + q) :=
  catCirc (numRows n q + q) (gridFam q hq hqn)

theorem gridFam_row (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) (r : Fin (numRows n q)) :
    gridFam (n := n) q hq hqn (Fin.castAdd q r) = rowCirc (n := n) q hq r := by
  simp only [gridFam, Fin.append_left]

theorem gridFam_col (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) (c : Fin q) :
    gridFam (n := n) q hq hqn (Fin.natAdd (numRows n q) c) = colCirc (n := n) q hq hqn c := by
  simp only [gridFam, Fin.append_right]

theorem sum_rowcard (q : ℕ) (hq : 0 < q) :
    (∑ r : Fin (numRows n q), (Finset.univ.filter (fun k : Fin n => k.val / q = r.val)).card) = n := by
  have hmap : Set.MapsTo (rowOf (n := n) q hq) (↑(Finset.univ : Finset (Fin n)))
      (↑(Finset.univ : Finset (Fin (numRows n q)))) := fun a _ => Finset.mem_univ _
  have h := Finset.card_eq_sum_card_fiberwise hmap
  rw [Finset.card_univ, Fintype.card_fin] at h
  conv_rhs => rw [h]
  apply Finset.sum_congr rfl
  intro r _
  have hf : (Finset.univ.filter (fun a : Fin n => rowOf (n := n) q hq a = r))
      = (Finset.univ.filter (fun k : Fin n => k.val / q = r.val)) := by
    apply Finset.filter_congr
    intro k _
    simp only [rowOf]
    exact ⟨fun hk => congrArg Fin.val hk, fun hk => Fin.ext hk⟩
  rw [hf]

theorem sum_colcard (q : ℕ) (hq : 0 < q) :
    (∑ c : Fin q, (Finset.univ.filter (fun k : Fin n => k.val % q = c.val)).card) = n := by
  have hmap : Set.MapsTo (colOf (n := n) q hq) (↑(Finset.univ : Finset (Fin n)))
      (↑(Finset.univ : Finset (Fin q))) := fun a _ => Finset.mem_univ _
  have h := Finset.card_eq_sum_card_fiberwise hmap
  rw [Finset.card_univ, Fintype.card_fin] at h
  conv_rhs => rw [h]
  apply Finset.sum_congr rfl
  intro c _
  have hf : (Finset.univ.filter (fun a : Fin n => colOf (n := n) q hq a = c))
      = (Finset.univ.filter (fun k : Fin n => k.val % q = c.val)) := by
    apply Finset.filter_congr
    intro k _
    simp only [colOf]
    exact ⟨fun hk => congrArg Fin.val hk, fun hk => Fin.ext hk⟩
  rw [hf]

theorem nonempty_rowFiber (q : ℕ) (hq : 0 < q) (r : Fin (numRows n q)) :
    (Finset.univ.filter (fun k : Fin n => k.val / q = r.val)).Nonempty := by
  have := rowList_ne (n := n) q hq r
  rw [rowList, Ne, Finset.toList_eq_nil] at this
  by_contra hc; rw [Finset.not_nonempty_iff_eq_empty] at hc; exact this hc

theorem nonempty_colFiber (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) (c : Fin q) :
    (Finset.univ.filter (fun k : Fin n => k.val % q = c.val)).Nonempty := by
  have := colList_ne (n := n) q hq hqn c
  rw [colList, Ne, Finset.toList_eq_nil] at this
  by_contra hc; rw [Finset.not_nonempty_iff_eq_empty] at hc; exact this hc

theorem sum_rowcard_sub (q : ℕ) (hq : 0 < q) :
    (∑ r : Fin (numRows n q), ((Finset.univ.filter (fun k : Fin n => k.val / q = r.val)).card - 1))
      = n - numRows n q := by
  have hall : ∀ r ∈ (Finset.univ : Finset (Fin (numRows n q))),
      1 ≤ (Finset.univ.filter (fun k : Fin n => k.val / q = r.val)).card := by
    intro r _
    exact Finset.Nonempty.card_pos (nonempty_rowFiber (n := n) q hq r)
  rw [Finset.sum_tsub_distrib (Finset.univ) hall, sum_rowcard (n := n) q hq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem sum_colcard_sub (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) :
    (∑ c : Fin q, ((Finset.univ.filter (fun k : Fin n => k.val % q = c.val)).card - 1))
      = n - q := by
  have hall : ∀ c ∈ (Finset.univ : Finset (Fin q)),
      1 ≤ (Finset.univ.filter (fun k : Fin n => k.val % q = c.val)).card := by
    intro c _
    exact Finset.Nonempty.card_pos (nonempty_colFiber (n := n) q hq hqn c)
  rw [Finset.sum_tsub_distrib (Finset.univ) hall, sum_colcard (n := n) q hq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem numRows_le_n (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) : numRows n q ≤ n := by
  unfold numRows
  rw [Nat.div_le_iff_le_mul hq]
  have h1 : 1 ≤ n := le_trans hq hqn
  have key : (n + q - 1) = n + (q - 1) := by omega
  rw [key]
  have h2 : n ≤ n * q := by
    calc n = n * 1 := (mul_one n).symm
      _ ≤ n * q := Nat.mul_le_mul_left n hq
  have h3 : q - 1 ≤ n * q := by
    calc q - 1 ≤ q := Nat.sub_le _ _
      _ = 1 * q := (one_mul q).symm
      _ ≤ n * q := Nat.mul_le_mul_right q h1
  omega

theorem gridVecCirc_size (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) :
    (gridVecCirc (n := n) q hq hqn).size = 2 * n - numRows n q - q := by
  rw [gridVecCirc, catCirc_size, Fin.sum_univ_add]
  have hr : (∑ r : Fin (numRows n q), (gridFam (n := n) q hq hqn (Fin.castAdd q r)).size)
      = ∑ r : Fin (numRows n q), ((Finset.univ.filter (fun k : Fin n => k.val / q = r.val)).card - 1) := by
    apply Finset.sum_congr rfl
    intro r _; rw [gridFam_row, rowCirc_size]
  have hc : (∑ c : Fin q, (gridFam (n := n) q hq hqn (Fin.natAdd (numRows n q) c)).size)
      = ∑ c : Fin q, ((Finset.univ.filter (fun k : Fin n => k.val % q = c.val)).card - 1) := by
    apply Finset.sum_congr rfl
    intro c _; rw [gridFam_col, colCirc_size]
  have hR : numRows n q ≤ n := numRows_le_n (n := n) q hq hqn
  have hA : (∑ r : Fin (numRows n q), ((Finset.univ.filter (fun k : Fin n => k.val / q = r.val)).card - 1)) = n - numRows n q :=
    sum_rowcard_sub (n := n) q hq
  have hB : (∑ c : Fin q, ((Finset.univ.filter (fun k : Fin n => k.val % q = c.val)).card - 1)) = n - q :=
    sum_colcard_sub (n := n) q hq hqn
  rw [hr, hc, hA, hB]
  omega

theorem gridVecCirc_computes (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) :
    (gridVecCirc (n := n) q hq hqn).Computes interp (gridVec (n := n) q hq) := by
  intro x; funext o
  rw [gridVecCirc, catCirc_eval]
  induction o using Fin.addCases with
  | left r =>
    show (gridFam (n := n) q hq hqn (Fin.castAdd q r)).eval interp x ⟨0, by omega⟩ = gridVec (n := n) q hq x (Fin.castAdd q r)
    rw [gridFam_row, gridVec, Fin.append_left]
    exact congrFun (rowCirc_computes q hq r x) ⟨0, by omega⟩
  | right c =>
    show (gridFam (n := n) q hq hqn (Fin.natAdd (numRows n q) c)).eval interp x ⟨0, by omega⟩ = gridVec (n := n) q hq x (Fin.natAdd (numRows n q) c)
    rw [gridFam_col, gridVec, Fin.append_right]
    exact congrFun (colCirc_computes q hq hqn c x) ⟨0, by omega⟩

theorem gridVecCirc_depth0 (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) :
    ∀ o, andWireDepth (gridVecCirc (n := n) q hq hqn).program ((gridVecCirc (n := n) q hq hqn).outputs o) = 0 := by
  rw [gridVecCirc]
  apply catCirc_depth0
  intro o
  induction o using Fin.addCases with
  | left r => rw [gridFam_row]; exact rowCirc_depth0 q hq r
  | right c => rw [gridFam_col]; exact colCirc_depth0 q hq hqn c


theorem depth3_gridFun_of (p q : ℕ) (cp : Circuit p 1) (cs : Circuit q 1)
    (hcp : cp.Computes interp (single (threshold p 2))) (hcs : cs.Computes interp (single (threshold q 2)))
    (hdp : Depth3 cp) (hds : Depth3 cs) :
    ∃ (t : Circuit (p + q) 1), Depth3 t ∧
      t.Computes interp (single (fun y : Fin (p+q) → Bool =>
        (threshold p 2 (fun r => y (Fin.castAdd q r))) || (threshold q 2 (fun c' => y (Fin.natAdd p c'))))) ∧
      t.size = cp.size + cs.size + 1 := by
  let tp : Circuit (p+q) 1 := cp.mapInputs (Fin.castAdd q)
  let tq : Circuit (p+q) 1 := cs.mapInputs (Fin.natAdd p)
  have hd3p : Depth3 tp := Depth3_mapInputs cp _ hdp
  have hd3q : Depth3 tq := Depth3_mapInputs cs _ hds
  have hcompp : tp.Computes interp (single (fun y : Fin (p+q) → Bool => threshold p 2 (fun r => y (Fin.castAdd q r)))) := by
    intro y; rw [show tp.eval interp y = cp.eval interp (fun r => y (Fin.castAdd q r)) from by
      rw [show tp = cp.mapInputs (Fin.castAdd q) from rfl, Circuit.eval_mapInputs]; rfl]
    rw [hcp]; rfl
  have hcompq : tq.Computes interp (single (fun y : Fin (p+q) → Bool => threshold q 2 (fun c' => y (Fin.natAdd p c')))) := by
    intro y; rw [show tq.eval interp y = cs.eval interp (fun c' => y (Fin.natAdd p c')) from by
      rw [show tq = cs.mapInputs (Fin.natAdd p) from rfl, Circuit.eval_mapInputs]; rfl]
    rw [hcs]; rfl
  refine ⟨orTwoCirc tp tq, orTwoCirc_depth3 tp tq hd3p hd3q, ?_, ?_⟩
  · have h := orTwoCirc_computes tp tq hcompp hcompq
    exact h
  · rw [orTwoCirc_size]
    show cp.size + cs.size + 1 = cp.size + cs.size + 1
    rfl


/-- Compose the depth-0 grid vector circuit with a depth-3 `gridFun` tail, giving a depth-3
circuit for `T_n^2` of size `(gridVec size) + (tail size)`. -/
theorem grid_comp_one (q : ℕ) (hq : 0 < q) (hqn : q ≤ n)
    (V : Circuit n (numRows n q + q)) (T : Circuit (numRows n q + q) 1)
    (hVcomp : V.Computes interp (gridVec (n := n) q hq))
    (hVdepth : ∀ o, andWireDepth V.program (V.outputs o) = 0)
    (hTcomp : T.Computes interp (single (gridFun (n := n) q)))
    (hTdepth : T.program.trace (depthInterpretation andCost) (fun _ => 0)
        (T.outputs ⟨0, by omega⟩) ≤ 1) :
    (T.comp V).Computes interp (single (threshold n 2)) ∧
    Depth3 (T.comp V) ∧
    (T.comp V).size = V.size + T.size := by
  refine ⟨?_, ?_, rfl⟩
  · intro x; funext o
    rw [Circuit.eval_comp, hVcomp, hTcomp]
    show gridFun (n := n) q (gridVec (n := n) q hq x) = threshold n 2 x
    exact gridFun_gridVec q hq x
  · unfold Depth3 andDepth
    exact andWireDepth_comp_le V T 0 1 (fun o => le_of_eq (hVdepth o)) hTdepth


/-- Helper: a circuit computing `T_p^2` has output AND-depth `≤ 1` iff `Depth3`. -/
theorem depth3_trace_le {m : ℕ} (c : Circuit m 1) (h : Depth3 c) :
    c.program.trace (depthInterpretation andCost) (fun _ => 0) (c.outputs ⟨0, by omega⟩) ≤ 1 := by
  unfold Depth3 andDepth at h; exact h

/-- One-step decomposition: from depth-3 circuits for `T_p^2` and `T_q^2` (with `pq ≥ n`... here
`q`, `p = numRows`), build a depth-3 circuit for `T_n^2` of size `2n - p - q + 1 + cp.size + cq.size`.
Uses `gridVecCirc` (depth 0) composed with a depth-3 gridFun tail. -/
theorem threshold_two_depth3_of (q : ℕ) (hq : 0 < q) (hqn : q ≤ n)
    (cp : Circuit (numRows n q) 1) (cq : Circuit q 1)
    (hcp : cp.Computes interp (single (threshold (numRows n q) 2)))
    (hcq : cq.Computes interp (single (threshold q 2)))
    (hdp : Depth3 cp) (hdq : Depth3 cq) :
    ∃ c : Circuit n 1, Depth3 c ∧ c.Computes interp (single (threshold n 2)) ∧
      c.size = (2 * n - numRows n q - q) + 1 + cp.size + cq.size := by
  obtain ⟨T, hTdepth, hTcomp, hTsize⟩ := depth3_gridFun_of (numRows n q) q cp cq hcp hcq hdp hdq
  have hVdepth : ∀ o, andWireDepth (gridVecCirc (n := n) q hq hqn).program
      ((gridVecCirc (n := n) q hq hqn).outputs o) = 0 := gridVecCirc_depth0 q hq hqn
  have hTdepth2 : T.program.trace (depthInterpretation andCost) (fun _ => 0) (T.outputs ⟨0, by omega⟩) ≤ 1 :=
    depth3_trace_le T hTdepth
  obtain ⟨hcomp, hd3, hsz⟩ := grid_comp_one (n := n) q hq hqn (gridVecCirc q hq hqn) T
    (gridVecCirc_computes q hq hqn) hVdepth hTcomp hTdepth2
  refine ⟨T.comp (gridVecCirc q hq hqn), hd3, hcomp, ?_⟩
  rw [hsz, gridVecCirc_size, hTsize]
  ring




/-! #### Section 4: square-root arithmetic and the level-2 grid bound -/

theorem sqrt_succ_le (a : ℕ) : (a+1).sqrt ≤ a.sqrt + 1 := by
  have key : (a.sqrt + 1)^2 ≥ a + 1 := by
    have := Nat.lt_succ_sqrt a; nlinarith
  have h := Nat.sqrt_le (a+1)
  by_contra hc
  push Not at hc
  have e1 : (a.sqrt+1) * (a.sqrt+1) < (a+1).sqrt * (a.sqrt+1) :=
    Nat.mul_lt_mul_of_pos_right hc (show 0 < a.sqrt+1 by omega)
  have e2 : (a+1).sqrt * (a.sqrt+1) ≤ (a+1).sqrt * (a+1).sqrt :=
    Nat.mul_le_mul_left _ hc.le
  nlinarith [h, key, e1, e2]

theorem numRows_sqrt_succ_le (m : ℕ) : numRows m (m.sqrt + 1) ≤ m.sqrt + 1 := by
  unfold numRows
  rw [Nat.div_le_iff_le_mul (by omega : 0 < m.sqrt + 1)]
  have h : m < (m.sqrt+1)*(m.sqrt+1) := Nat.lt_succ_sqrt m
  have e : (m + (m.sqrt+1) - 1) = m + m.sqrt := by omega
  rw [e]
  have key : (m.sqrt+1)*(m.sqrt+1) + (m.sqrt+1) - 1 = (m.sqrt+1)*(m.sqrt+1) + m.sqrt := by omega
  rw [key]
  omega

theorem sqrt_add_two_le_self (m : ℕ) (hm : 4 ≤ m) : m.sqrt + 2 ≤ m := by
  have hs : 2 ≤ m.sqrt := by rw [Nat.le_sqrt]; omega
  have hsq : m.sqrt * m.sqrt ≤ m := Nat.sqrt_le m
  nlinarith

theorem numRows_sqrt_succ_ge_two (m : ℕ) (hm : 4 ≤ m) : 2 ≤ numRows m (m.sqrt + 1) := by
  unfold numRows
  rw [Nat.le_div_iff_mul_le (by omega : 0 < m.sqrt + 1)]
  have := sqrt_add_two_le_self m hm
  omega

theorem sqrt_succ_le_self (m : ℕ) (hm : 4 ≤ m) : m.sqrt + 1 ≤ m := by
  have := sqrt_add_two_le_self m hm
  omega

/-- Level-2 grid bound: for `m ≥ 4`, `C₃(T_m^2) ≤ 2m + 4·⌊√m⌋` by one grid split with
`depth3_twoPrefix` children. -/
theorem threshold_two_depth3_twoprefix (m : ℕ) (hm : 4 ≤ m) :
    ∃ c : Circuit m 1, Depth3 c ∧ c.Computes interp (single (threshold m 2)) ∧
      c.size ≤ 2 * m + 4 * m.sqrt := by
  have hq : 0 < m.sqrt + 1 := by omega
  have hqm : m.sqrt + 1 ≤ m := sqrt_succ_le_self m hm
  have hp2 : 2 ≤ numRows m (m.sqrt + 1) := numRows_sqrt_succ_ge_two m hm
  have hq2 : 2 ≤ m.sqrt + 1 := by
    have : 1 ≤ m.sqrt := by rw [Nat.le_sqrt]; omega
    omega
  obtain ⟨cp, hdp, hcp, hszp⟩ := depth3_twoPrefix (n := numRows m (m.sqrt + 1)) hp2
  obtain ⟨cq, hdq, hcq, hszq⟩ := depth3_twoPrefix (n := m.sqrt + 1) hq2
  obtain ⟨c, hd, hc, hsz⟩ := threshold_two_depth3_of (n := m) (m.sqrt + 1) hq hqm cp cq hcp hcq hdp hdq
  refine ⟨c, hd, hc, ?_⟩
  rw [hsz, hszp, hszq]
  have hpq : numRows m (m.sqrt + 1) ≤ m.sqrt + 1 := numRows_sqrt_succ_le m
  omega



theorem base_sq_le (m : ℕ) (hm : 2 ≤ m) (hm4 : m < 4) : 3*m - 4 ≤ 2*m + 4*m.sqrt := by
  interval_cases m <;> norm_num [Nat.sqrt_eq]

/-- Uniform child bound `C₃(T_m^2) ≤ 2m + 4⌊√m⌋` for all `m ≥ 2`. -/
theorem threshold_two_depth3_child (m : ℕ) (hm : 2 ≤ m) :
    ∃ c : Circuit m 1, Depth3 c ∧ c.Computes interp (single (threshold m 2)) ∧
      c.size ≤ 2 * m + 4 * m.sqrt := by
  by_cases h4 : 4 ≤ m
  · exact threshold_two_depth3_twoprefix m h4
  · push Not at h4
    obtain ⟨c, hd, hc, hsz⟩ := depth3_twoPrefix (n := m) hm
    refine ⟨c, hd, hc, ?_⟩
    rw [hsz]
    exact base_sq_le m hm h4



/-- **Section 4: the depth-3 upper bound for `T_n^2`.**  For every `n ≥ 4` there is a depth-3
(`⋁⋀⋁`) circuit computing `T_n^2` with at most `2n + 2⌊√n⌋ + 8⌊√(√n)⌋ + 11` gates.  Since
`2⌊√n⌋ ≤ 2√n` and `8⌊√(√n)⌋ = O(⁴√n)`, this is the paper's `C₃(T_n^2) ≤ 2n + 2√n + O(⁴√n)`. -/
theorem threshold_two_depth3_sqrt (n : ℕ) (hn : 4 ≤ n) :
    ∃ c : Circuit n 1, Depth3 c ∧ c.Computes interp (single (threshold n 2)) ∧
      c.size ≤ 2 * n + 2 * n.sqrt + 8 * (n.sqrt).sqrt + 11 := by
  have hqn : n.sqrt + 1 ≤ n := sqrt_succ_le_self n hn
  have hq : 0 < n.sqrt + 1 := by omega
  have hp2 : 2 ≤ numRows n (n.sqrt + 1) := numRows_sqrt_succ_ge_two n hn
  have hq2 : 2 ≤ n.sqrt + 1 := by
    have : 1 ≤ n.sqrt := by rw [Nat.le_sqrt]; omega
    omega
  obtain ⟨cp, hdp, hcp, hszp⟩ := threshold_two_depth3_child (numRows n (n.sqrt + 1)) hp2
  obtain ⟨cq, hdq, hcq, hszq⟩ := threshold_two_depth3_child (n.sqrt + 1) hq2
  obtain ⟨c, hd, hc, hsz⟩ :=
    threshold_two_depth3_of (n := n) (n.sqrt + 1) hq hqn cp cq hcp hcq hdp hdq
  refine ⟨c, hd, hc, ?_⟩
  rw [hsz]
  have hp : numRows n (n.sqrt + 1) ≤ n.sqrt + 1 := numRows_sqrt_succ_le n
  have hsp : (numRows n (n.sqrt + 1)).sqrt ≤ (n.sqrt).sqrt + 1 := by
    calc (numRows n (n.sqrt + 1)).sqrt ≤ (n.sqrt + 1).sqrt := Nat.sqrt_le_sqrt hp
      _ ≤ (n.sqrt).sqrt + 1 := sqrt_succ_le n.sqrt
  have hsq : (n.sqrt + 1).sqrt ≤ (n.sqrt).sqrt + 1 := sqrt_succ_le n.sqrt
  have hcp2 : cp.size ≤ 2 * numRows n (n.sqrt+1) + 4 * ((n.sqrt).sqrt + 1) := by omega
  have hcq2 : cq.size ≤ 2 * (n.sqrt+1) + 4 * ((n.sqrt).sqrt + 1) := by omega
  omega


end ThreshMon

/-! ### Shared row-gate / operand-support machinery (used by both Theorem 2 and Theorem 3) -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

open Cslib.Circuits
namespace ThreshMon
namespace Lin

/-- The support (set of true columns) of a row of a Boolean matrix. -/
def rowSupport {nr nc : ℕ} (A : BMat nr nc) (i : Fin nr) : Finset (Fin nc) :=
  Finset.univ.filter (fun j => A i j = true)

@[simp] theorem mem_rowSupport {nr nc : ℕ} (A : BMat nr nc) (i : Fin nr) (j : Fin nc) :
    j ∈ rowSupport A i ↔ A i j = true := by
  simp [rowSupport]

/-- Two rows of a Boolean matrix are comparable when one is pointwise `≤` the other. -/
def RowsIncomparable {nr nc : ℕ} (A : BMat nr nc) : Prop :=
  ∀ i i' : Fin nr, i ≠ i' → ¬ (A i ≤ A i')

namespace Circuit

variable {n : ℕ}

/-- The support of a vertex: the inputs that can reach it. -/
noncomputable def support (C : Circuit n) (v : Fin C.N) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => C.Reach (C.inputVertex j) v)

theorem mem_support (C : Circuit n) (v : Fin C.N) (j : Fin n) :
    j ∈ C.support v ↔ C.Reach (C.inputVertex j) v := by
  classical
  simp [support]

theorem support_input (C : Circuit n) (i : Fin n) :
    C.support (C.inputVertex i) = {i} := by
  classical
  ext j
  rw [mem_support, Finset.mem_singleton]
  exact C.reach_inputVertex j i

theorem support_noninput (C : Circuit n) (t : Fin (C.N - n)) (j : Fin n) :
    j ∈ C.support (C.idx t) ↔ ∃ u ∈ C.preds t, j ∈ C.support u := by
  classical
  rw [mem_support]
  constructor
  · intro h
    have hb : ¬ (C.idx t).1 < n := by simp [Circuit.idx]
    rcases C.reach_cases_noninput h hb with heq | ⟨s, p, hidx, hreach⟩
    · exfalso
      have hv := congrArg Fin.val heq
      simp [Circuit.inputVertex, Circuit.idx] at hv
      omega
    · have hs : s = t := C.idx_inj hidx
      subst s
      exact ⟨(C.preds t).get p, List.get_mem _ p, (mem_support C _ j).mpr hreach⟩
  · rintro ⟨u, hu, hj⟩
    rw [mem_support] at hj
    obtain ⟨p, hp⟩ := List.get_of_mem hu
    exact hj.trans (C.reach_step ⟨t, p, hp, rfl⟩)

/-- The represented vector is the indicator of the support. -/
theorem repr_eq_true_iff (C : Circuit n) (v : Fin C.N) (j : Fin n) :
    C.repr v j = true ↔ j ∈ C.support v := by
  rw [mem_support]
  simp only [Circuit.repr]
  by_cases h : C.Reach (C.inputVertex j) v <;> simp [h]

theorem pred_support_subset (C : Circuit n) (t : Fin (C.N - n)) {u : Fin C.N}
    (hu : u ∈ C.preds t) : C.support u ⊆ C.support (C.idx t) := by
  intro j hj
  rw [support_noninput]; exact ⟨u, hu, hj⟩

theorem support_eq_biUnion (C : Circuit n) (t : Fin (C.N - n)) :
    C.support (C.idx t)
      = ((C.preds t).toFinset).biUnion (fun u => C.support u) := by
  ext j
  rw [support_noninput, Finset.mem_biUnion]
  constructor
  · rintro ⟨u, hu, hj⟩; exact ⟨u, List.mem_toFinset.mpr hu, hj⟩
  · rintro ⟨u, hu, hj⟩; exact ⟨u, List.mem_toFinset.mp hu, hj⟩

theorem boolfun_eq_iff {N : ℕ} (f g : Fin N → Bool) :
    f = g ↔ ∀ j, (f j = true ↔ g j = true) := by
  constructor
  · intro h j; rw [h]
  · intro h; funext j
    have := h j
    cases hf : f j <;> cases hg : g j <;> simp_all

theorem repr_eq_iff {nr : ℕ} (C : Circuit n) (A : BMat nr n) (i : Fin nr) (v : Fin C.N) :
    C.repr v = A i ↔ C.support v = rowSupport A i := by
  rw [boolfun_eq_iff]
  constructor
  · intro h; ext j
    have h1 : (j ∈ C.support v) ↔ (C.repr v j = true) := (repr_eq_true_iff C v j).symm
    have h2 : (j ∈ rowSupport A i) ↔ (A i j = true) := mem_rowSupport A i j
    rw [h1, h2]; exact h j
  · intro h j
    have h2 : j ∈ C.support v ↔ j ∈ rowSupport A i := by rw [h]
    have h1 : (C.repr v j = true) ↔ (j ∈ C.support v) := repr_eq_true_iff C v j
    have h3 : (j ∈ rowSupport A i) ↔ (A i j = true) := mem_rowSupport A i j
    rw [h1, h2, h3]


theorem support_mono_edge (C : Circuit n) {v w : Fin C.N} (h : C.Edge v w) :
    C.support v ⊆ C.support w := by
  intro j hj
  rw [mem_support] at hj ⊢
  exact hj.trans (C.reach_step h)

/-- Every vertex has a non-empty support: inputs support themselves and gates absorb a
predecessor's support. -/
theorem support_nonempty_aux (C : Circuit n) :
    ∀ k, ∀ v : Fin C.N, v.1 = k → (C.support v).Nonempty := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hv
    by_cases hk : k < n
    · have hv' : v = C.inputVertex ⟨k, hk⟩ := Fin.ext (by simp [inputVertex, hv])
      rw [hv', support_input]; exact ⟨⟨k, hk⟩, Finset.mem_singleton_self _⟩
    · have hge : n ≤ k := by omega
      have ht : k - n < C.N - n := by omega
      set t : Fin (C.N - n) := ⟨k - n, ht⟩ with htdef
      have hidx : C.idx t = v := by apply Fin.ext; simp only [idx, t, Fin.val_mk, hv]; omega
      obtain ⟨u, hu⟩ := List.exists_mem_of_length_pos (C.reduced t)
      obtain ⟨p, hp⟩ := List.get_of_mem hu
      have hvw : u.1 < k := by
        have := C.acyclic t u hu; simp only [idx, t, Fin.val_mk] at this; omega
      obtain ⟨j, hj⟩ := ih u.1 hvw u rfl
      refine ⟨j, ?_⟩
      rw [mem_support] at hj ⊢
      rw [← hidx]
      exact hj.trans (C.reach_step ⟨t, p, hp, rfl⟩)

theorem support_nonempty (C : Circuit n) (v : Fin C.N) : (C.support v).Nonempty :=
  C.support_nonempty_aux v.1 v rfl

end Circuit

/-! ### Matrix structure facts -/

namespace MatrixFacts

/-- Weight of a row. -/
def rowWeight {nr nc : ℕ} (A : BMat nr nc) (i : Fin nr) : ℕ := (rowSupport A i).card

theorem mem_rowSupport_iff {nr nc : ℕ} (A : BMat nr nc) (i : Fin nr) (j : Fin nc) :
    j ∈ rowSupport A i ↔ A i j = true := mem_rowSupport A i j

/-- A row is zero iff its support is empty. -/
theorem rowSupport_empty_iff {nr nc : ℕ} (A : BMat nr nc) (i : Fin nr) :
    rowSupport A i = ∅ ↔ ∀ j, A i j = false := by
  rw [rowSupport, Finset.filter_eq_empty_iff]
  simp

/-- If two rows are pointwise comparable via supports `⊆`, they are comparable in the matrix order. -/
theorem rowSupport_subset_of_le {nr nc : ℕ} (A : BMat nr nc) {i i' : Fin nr}
    (h : A i ≤ A i') : rowSupport A i ⊆ rowSupport A i' := by
  intro j hj
  rw [mem_rowSupport] at hj ⊢
  have := h j
  rw [bool_le_iff] at this
  exact this hj

theorem le_of_rowSupport_subset {nr nc : ℕ} (A : BMat nr nc) {i i' : Fin nr}
    (h : rowSupport A i ⊆ rowSupport A i') : A i ≤ A i' := by
  intro j
  rw [bool_le_iff]
  intro hj
  rw [← mem_rowSupport] at hj ⊢
  exact h hj

/-- Pairwise incomparability rules out zero rows (when there are at least two rows). -/
theorem no_zero_row {nr nc : ℕ} {A : BMat nr nc} (hinc : RowsIncomparable A)
    (h1 : 1 < nr) (i : Fin nr) : rowSupport A i ≠ ∅ := by
  intro himp
  obtain ⟨i', hi'⟩ : ∃ i' : Fin nr, i' ≠ i := by
    by_contra hcon
    push Not at hcon
    have hcard : Fintype.card (Fin nr) ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      exact (hcon a).trans (hcon b).symm
    simp at hcard; omega
  have hzero : A i ≤ A i' := le_of_rowSupport_subset A (by rw [himp]; exact Finset.empty_subset _)
  exact hinc i i' (Ne.symm hi') hzero

/-- For a weight-`1` row, its single true column is private: every other row is `false` there. -/
theorem unit_column_private {nr nc : ℕ} {A : BMat nr nc} (hinc : RowsIncomparable A)
    {i : Fin nr} {j : Fin nc} (hi : rowSupport A i = {j}) (i' : Fin nr) (hi' : i' ≠ i) :
    A i' j = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  have hsub : rowSupport A i ⊆ rowSupport A i' := by
    rw [hi]
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk; rw [mem_rowSupport]; exact h
  exact hinc i i' (Ne.symm hi') (le_of_rowSupport_subset A hsub)

/-- Distinct (incomparable) rows have distinct supports. -/
theorem rowSupport_injective {nr nc : ℕ} {A : BMat nr nc} (hinc : RowsIncomparable A) :
    Function.Injective (rowSupport A) := by
  intro i j h
  by_contra hne
  exact hinc i j hne (le_of_rowSupport_subset A (le_of_eq h))

/-- Distinct weight-`1` rows have distinct unit columns. -/
theorem unit_column_injective {nr nc : ℕ} {A : BMat nr nc} (hinc : RowsIncomparable A)
    {i i' : Fin nr} {j j' : Fin nc}
    (hi : rowSupport A i = {j}) (hi' : rowSupport A i' = {j'}) (hne : i ≠ i') : j ≠ j' := by
  intro hjj
  have := unit_column_private hinc hi i' (Ne.symm hne)
  rw [hjj] at this
  have hmem : j' ∈ rowSupport A i' := by rw [hi']; simp
  rw [mem_rowSupport] at hmem
  rw [hmem] at this
  exact absurd this (by simp)

end MatrixFacts

/-! ### Binary circuits -/

namespace Circuit

variable {nc : ℕ}

/-- A circuit is *binary* when every non-input vertex has exactly two predecessors.  In this model
`equivComplexity C` (the number of binary `∨`-gates) equals `complexity C` (the number of gates). -/
def IsBinary (C : Circuit nc) : Prop := ∀ t : Fin (C.N - nc), (C.preds t).length = 2

theorem edgeCount_of_binary (C : Circuit nc) (h : C.IsBinary) :
    C.edgeCount = 2 * C.complexity := by
  unfold Circuit.edgeCount Circuit.complexity
  rw [Finset.sum_congr rfl (fun t (_ : t ∈ Finset.univ) => h t)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem equivComplexity_of_binary (C : Circuit nc) (h : C.IsBinary) :
    C.equivComplexity = C.complexity := by
  unfold Circuit.equivComplexity
  have := edgeCount_of_binary C h
  unfold Circuit.complexity at this ⊢
  omega

end Circuit


/-! ### The minimal row gate and its operands -/

namespace Circuit

open MatrixFacts

variable {nc : ℕ} {nr : ℕ}

/-- Rows of weight at least two: the rows that must be computed at a genuine branching gate. -/
def heavyRows (A : BMat nr nc) : Finset (Fin nr) :=
  Finset.univ.filter (fun i => 2 ≤ (rowSupport A i).card)

@[simp] theorem mem_heavyRows (A : BMat nr nc) (i : Fin nr) :
    i ∈ heavyRows A ↔ 2 ≤ (rowSupport A i).card := by
  simp [heavyRows]

/-- Number of rows of weight `1`. -/
def lightRowCount (A : BMat nr nc) : ℕ :=
  (Finset.univ.filter (fun i => (rowSupport A i).card = 1)).card

end Circuit

end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts

variable {nc nr : ℕ}

theorem support_eq_of_repr {A : BMat nr nc} {C : Circuit nc} (ρ : Fin nr → Fin C.N)
    (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr) :
    C.support (ρ i) = rowSupport A i := (repr_eq_iff C A i (ρ i)).mp (hρ i)

theorem noninput_of_card_ge_two {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hρ : ∀ i, C.repr (ρ i) = A i) {i : Fin nr} (hi : 2 ≤ (rowSupport A i).card) :
    ¬ (ρ i).1 < nc := by
  intro hlt
  have hin : ρ i = C.inputVertex ⟨(ρ i).1, hlt⟩ := Fin.ext rfl
  have hsupp := support_eq_of_repr ρ hρ i
  rw [hin, support_input] at hsupp
  rw [← hsupp] at hi; simp at hi

noncomputable def rowGate {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr) (hi : 2 ≤ (rowSupport A i).card) :
    Fin (C.N - nc) :=
  Fin.find (p := fun t => C.support (C.idx t) = rowSupport A i) (by
    have hb := noninput_of_card_ge_two hρ hi
    refine ⟨C.tIdx (ρ i) hb, ?_⟩
    rw [C.idx_tIdx hb]; exact support_eq_of_repr ρ hρ i)

theorem rowGate_spec {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr) (hi : 2 ≤ (rowSupport A i).card) :
    C.support (C.idx (rowGate hρ i hi)) = rowSupport A i :=
  Fin.find_spec (p := fun t => C.support (C.idx t) = rowSupport A i) _

theorem rowGate_min {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr) (hi : 2 ≤ (rowSupport A i).card)
    {s : Fin (C.N - nc)} (hs : C.support (C.idx s) = rowSupport A i) :
    rowGate hρ i hi ≤ s := Fin.find_le hs

theorem rowGate_operand_ssubset {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr) (hi : 2 ≤ (rowSupport A i).card)
    {u : Fin C.N} (hu : u ∈ C.preds (rowGate hρ i hi)) :
    C.support u ⊂ rowSupport A i := by
  classical
  have hspec := rowGate_spec hρ i hi
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · rw [← hspec]; exact pred_support_subset C (rowGate hρ i hi) hu
  · intro heq
    have hsub2 : C.support u = C.support (C.idx (rowGate hρ i hi)) := by rw [heq, hspec]
    have hlt : u.1 < (C.idx (rowGate hρ i hi)).1 := by
      have h := C.acyclic (rowGate hρ i hi) u hu
      have hidxval : (C.idx (rowGate hρ i hi)).1 = nc + (rowGate hρ i hi).1 := rfl
      rw [hidxval]; exact h
    have hnu : ¬ u.1 < nc := by
      intro hui
      have hui' : u = C.inputVertex ⟨u.1, hui⟩ := Fin.ext rfl
      rw [hui', support_input] at hsub2
      have h1 : (C.support (C.idx (rowGate hρ i hi))).card = 1 := by rw [← hsub2]; simp
      rw [hspec] at h1; omega
    have hs : C.support (C.idx (C.tIdx u hnu)) = rowSupport A i := by
      rw [C.idx_tIdx hnu, hsub2, hspec]
    have hle := rowGate_min hρ i hi hs
    have hvit : (rowGate hρ i hi).1 ≤ (C.tIdx u hnu).1 := hle
    have htval : (C.tIdx u hnu).1 = u.1 - nc := rfl
    have hidxval : (C.idx (rowGate hρ i hi)).1 = nc + (rowGate hρ i hi).1 := rfl
    omega

theorem idx_Binary_preds {C : Circuit nc} (hbin : C.IsBinary) (t : Fin (C.N - nc)) :
    ∃ u v : Fin C.N, C.preds t = [u, v] :=
  List.length_eq_two.mp (hbin t)

theorem support_gate_union {C : Circuit nc} {t : Fin (C.N - nc)} {u v : Fin C.N}
    (h : C.preds t = [u, v]) : C.support (C.idx t) = C.support u ∪ C.support v := by
  rw [support_eq_biUnion, h]
  rw [List.toFinset_cons, List.toFinset_cons, List.toFinset_nil]
  rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_empty]
  rw [Finset.union_empty]

theorem rowGate_split {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr)
    (hi : 2 ≤ (rowSupport A i).card) :
    ∃ u v : Fin C.N, C.preds (rowGate hρ i hi) = [u, v]
      ∧ C.support u ⊂ rowSupport A i ∧ C.support v ⊂ rowSupport A i ∧ u ≠ v := by
  classical
  obtain ⟨u, v, huv⟩ := idx_Binary_preds hbin (rowGate hρ i hi)
  have hspec := rowGate_spec hρ i hi
  have hss : ∀ w ∈ C.preds (rowGate hρ i hi), C.support w ⊂ rowSupport A i :=
    fun w hw => rowGate_operand_ssubset hρ i hi hw
  refine ⟨u, v, huv, hss u (by rw [huv]; simp), hss v (by rw [huv]; simp), ?_⟩
  intro heq
  subst heq
  have hunion := support_gate_union huv
  have hun_eq : C.support u = rowSupport A i := by
    rw [← hspec, hunion, Finset.union_self]
  have h1 := hss u (by rw [huv]; simp)
  obtain ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.mp h1
  exact hne hun_eq

namespace Counting

variable {nc nr : ℕ}

-- choice of the two operands
theorem exists_pair_spec {C : Circuit nc} {S : Finset (Fin nc)} {t : Fin (C.N - nc)}
    (h : ∃ u v : Fin C.N, C.preds t = [u, v] ∧ C.support u ⊂ S ∧ C.support v ⊂ S ∧ u ≠ v) :
    ∃ p : Fin C.N × Fin C.N,
      C.preds t = [p.1, p.2] ∧ C.support p.1 ⊂ S ∧ C.support p.2 ⊂ S ∧ p.1 ≠ p.2 := by
  obtain ⟨u, v, h1, h2, h3, h4⟩ := h
  exact ⟨(u, v), h1, h2, h3, h4⟩

noncomputable def opW {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr)
    (hi : 2 ≤ (rowSupport A i).card) : Fin C.N × Fin C.N :=
  Classical.choose (exists_pair_spec (rowGate_split hbin hρ i hi))

theorem opW_spec {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr)
    (hi : 2 ≤ (rowSupport A i).card) :
    C.preds (rowGate hρ i hi) = [(opW hbin hρ i hi).1, (opW hbin hρ i hi).2]
      ∧ C.support (opW hbin hρ i hi).1 ⊂ rowSupport A i
      ∧ C.support (opW hbin hρ i hi).2 ⊂ rowSupport A i
      ∧ (opW hbin hρ i hi).1 ≠ (opW hbin hρ i hi).2 :=
  Classical.choose_spec (exists_pair_spec (rowGate_split hbin hρ i hi))

/-- support of the two operands union to rowSupport. -/
theorem opW_union {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr)
    (hi : 2 ≤ (rowSupport A i).card) :
    C.support (opW hbin hρ i hi).1 ∪ C.support (opW hbin hρ i hi).2 = rowSupport A i := by
  have hspec := opW_spec hbin hρ i hi
  rw [← support_gate_union hspec.1, rowGate_spec hρ i hi]

theorem opW_supp_ne {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr)
    (hi : 2 ≤ (rowSupport A i).card) :
    C.support (opW hbin hρ i hi).1 ≠ C.support (opW hbin hρ i hi).2 := by
  intro heq
  have hsub := (opW_spec hbin hρ i hi).2.1
  have hu := opW_union hbin hρ i hi
  rw [← heq, Finset.union_self] at hu
  obtain ⟨_, hne⟩ := Finset.ssubset_iff_subset_ne.mp hsub
  exact hne hu

/-- The unordered pair of operand supports of a heavy row. -/
noncomputable def opPair {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr)
    (hi : 2 ≤ (rowSupport A i).card) : Finset (Finset (Fin nc)) :=
  {C.support (opW hbin hρ i hi).1, C.support (opW hbin hρ i hi).2}

theorem opPair_card {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr)
    (hi : 2 ≤ (rowSupport A i).card) : (opPair hbin hρ i hi).card = 2 := by
  rw [opPair, Finset.card_pair (opW_supp_ne hbin hρ i hi)]

/-- The union of a finite set of supports (as `biUnion id`). -/
noncomputable def unionOf (s : Finset (Finset (Fin nc))) : Finset (Fin nc) := s.biUnion id

theorem unionOf_pair (a b : Finset (Fin nc)) :
    unionOf ({a, b} : Finset (Finset (Fin nc))) = a ∪ b := by
  ext x
  rw [unionOf, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨s, hs, hx⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact ⟨a, by simp, hx⟩
    · exact ⟨b, by simp, hx⟩

/-- distinct heavy rows give distinct operand-support pairs (union determines the pair). -/
theorem opPair_inj {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A)
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    {i j : Fin nr} (hi : 2 ≤ (rowSupport A i).card) (hj : 2 ≤ (rowSupport A j).card)
    (hp : opPair hbin hρ i hi = opPair hbin hρ j hj) : i = j := by
  classical
  by_contra hne
  have hu1 : C.support (opW hbin hρ i hi).1 ∪ C.support (opW hbin hρ i hi).2 = rowSupport A i :=
    opW_union hbin hρ i hi
  have hu2 : C.support (opW hbin hρ j hj).1 ∪ C.support (opW hbin hρ j hj).2 = rowSupport A j :=
    opW_union hbin hρ j hj
  have hpair_eq : opPair hbin hρ i hi = opPair hbin hρ j hj := hp
  have hunion_eq : unionOf (opPair hbin hρ i hi) = unionOf (opPair hbin hρ j hj) :=
    congrArg unionOf hpair_eq
  rw [opPair, unionOf_pair, hu1] at hunion_eq
  rw [opPair, unionOf_pair, hu2] at hunion_eq
  -- rowSupport i = rowSupport j, so A i <= A j, contradicting incomparability
  have hle : A i ≤ A j := le_of_rowSupport_subset A (le_of_eq hunion_eq)
  exact hinc i j hne hle

/-- The set of all operand supports occurring among heavy rows. -/
noncomputable def operandSupports {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) : Finset (Finset (Fin nc)) :=
  (heavyRows A).biUnion (fun i => if hi : 2 ≤ (rowSupport A i).card
    then ({C.support (opW hbin hρ i hi).1, C.support (opW hbin hρ i hi).2}
      : Finset (Finset (Fin nc)))
    else ∅)

theorem opPair_subset_operandSupports {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr)
    (hi : 2 ≤ (rowSupport A i).card) :
    opPair hbin hρ i hi ⊆ operandSupports hbin hρ := by
  intro p hp
  rw [operandSupports, Finset.mem_biUnion]
  refine ⟨i, by rw [mem_heavyRows]; exact hi, ?_⟩
  rw [dite_eq_left hi]
  exact hp

/-- The map from heavy rows to their operand pairs is injective on heavy rows. -/
theorem opPair_injOn_heavy {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    (heavyRows A).card ≤ ((operandSupports hbin hρ).powersetCard 2).card := by
  classical
  -- map each heavy row i to opPair i; injective
  set f : Fin nr → Finset (Finset (Fin nc)) := fun i =>
    if hi : 2 ≤ (rowSupport A i).card then opPair hbin hρ i hi else ∅ with hf
  have hf_on : ∀ i ∈ heavyRows A, f i ∈ (operandSupports hbin hρ).powersetCard 2 := by
    intro i hi
    have h2 : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp hi
    simp only [hf, dite_eq_left h2]
    rw [Finset.mem_powersetCard]
    exact ⟨opPair_subset_operandSupports hbin hρ i h2, opPair_card hbin hρ i h2⟩
  have hf_inj : Set.InjOn f (↑(heavyRows A)) := by
    intro i hi j hj heq
    have h2i : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp (by simpa using hi)
    have h2j : 2 ≤ (rowSupport A j).card := (mem_heavyRows A j).mp (by simpa using hj)
    simp only [hf, dite_eq_left h2i, dite_eq_left h2j] at heq
    exact opPair_inj hinc hbin hρ h2i h2j heq
  have h := Finset.card_le_card_of_injOn f (by
    intro x hx; exact hf_on x (by simpa using hx)) hf_inj
  simp only [Finset.card_powersetCard] at h ⊢
  exact h

theorem operandSupports_nonempty {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) {S : Finset (Fin nc)}
    (hS : S ∈ operandSupports hbin hρ) : S.Nonempty := by
  classical
  rw [operandSupports, Finset.mem_biUnion] at hS
  obtain ⟨i, _, hSi⟩ := hS
  by_cases h2 : 2 ≤ (rowSupport A i).card
  · rw [dite_eq_left h2] at hSi
    rw [Finset.mem_insert, Finset.mem_singleton] at hSi
    rcases hSi with rfl | rfl
    · exact C.support_nonempty _
    · exact C.support_nonempty _
  · rw [dite_eq_right h2] at hSi
    simp at hSi

end Counting
end Circuit
end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts

variable {nc nr : ℕ}

/-- Rows of weight exactly one. -/
def lightRows (A : BMat nr nc) : Finset (Fin nr) :=
  Finset.univ.filter (fun i => (rowSupport A i).card = 1)

@[simp] theorem mem_lightRows (A : BMat nr nc) (i : Fin nr) :
    i ∈ lightRows A ↔ (rowSupport A i).card = 1 := by
  simp [lightRows]

/-- With no zero rows, the rows split into light (weight one) and heavy (weight at least two). -/
theorem heavy_add_light {A : BMat nr nc}
    (hnz : ∀ i, rowSupport A i ≠ ∅) :
    (heavyRows A).card + (lightRows A).card = nr := by
  classical
  have hdisj : Disjoint (heavyRows A) (lightRows A) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    rw [mem_heavyRows] at hi
    rw [mem_lightRows] at hi'
    omega
  have hunion : heavyRows A ∪ lightRows A = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_heavyRows, mem_lightRows, Finset.mem_univ, iff_true]
    have hne : (rowSupport A i).card ≠ 0 := by
      simpa [Finset.card_eq_zero] using hnz i
    omega
  have := Finset.card_union_of_disjoint hdisj
  rw [hunion] at this
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

end Circuit
end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting

variable {nc nr : ℕ}

/-- Operand supports of weight one (`B0`). -/
noncomputable def B0 {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) : Finset (Finset (Fin nc)) :=
  (operandSupports hbin hρ).filter (fun S => S.card = 1)

/-- Operand supports of weight at least two (`B1`). -/
noncomputable def B1 {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) : Finset (Finset (Fin nc)) :=
  (operandSupports hbin hρ).filter (fun S => 2 ≤ S.card)

theorem B0_B1_card {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    (B0 hbin hρ).card + (B1 hbin hρ).card = (operandSupports hbin hρ).card := by
  classical
  have hdisj : Disjoint (B0 hbin hρ) (B1 hbin hρ) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    rw [B0, Finset.mem_filter] at hS
    rw [B1, Finset.mem_filter] at hS'
    omega
  have hunion : B0 hbin hρ ∪ B1 hbin hρ = operandSupports hbin hρ := by
    ext S
    simp only [Finset.mem_union, B0, B1, Finset.mem_filter, iff_true]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have : S.card = 0 ∨ S.card = 1 ∨ 2 ≤ S.card := by omega
      rcases this with h0 | h1 | h2
      · -- card 0 impossible: operand supports are nonempty
        exfalso
        have hne := operandSupports_nonempty hbin hρ h
        rw [Finset.card_eq_zero] at h0
        rw [h0] at hne
        exact absurd hne (by simp)
      · left; exact ⟨h, h1⟩
      · right; exact ⟨h, h2⟩
  have := Finset.card_union_of_disjoint hdisj
  rw [hunion] at this; omega

end Counting
end Circuit
end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting

variable {nc nr : ℕ}

theorem B0_card_eq_one {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    {S : Finset (Fin nc)} (hS : S ∈ B0 hbin hρ) : S.card = 1 := by
  rw [B0, Finset.mem_filter] at hS; exact hS.2

theorem B0_exists_heavy {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    {S : Finset (Fin nc)} (hS : S ∈ B0 hbin hρ) :
    ∃ i : Fin nr, 2 ≤ (rowSupport A i).card ∧ S ⊆ rowSupport A i := by
  classical
  rw [B0, Finset.mem_filter, operandSupports, Finset.mem_biUnion] at hS
  obtain ⟨hSund, _⟩ := hS
  obtain ⟨i, _, hSi⟩ := hSund
  by_cases h2 : 2 ≤ (rowSupport A i).card
  · refine ⟨i, h2, ?_⟩
    rw [dite_eq_left h2] at hSi
    rw [Finset.mem_insert, Finset.mem_singleton] at hSi
    rcases hSi with rfl | rfl
    · exact (opW_spec hbin hρ i h2).2.1.subset
    · exact (opW_spec hbin hρ i h2).2.2.1.subset
  · rw [dite_eq_right h2] at hSi; simp at hSi

/-- Columns that are the private true column of a weight-one row. -/
def unitColumns (A : BMat nr nc) : Finset (Fin nc) :=
  (lightRows A).biUnion (fun i => rowSupport A i)

theorem light_row_singleton {A : BMat nr nc} {i : Fin nr}
    (hi : i ∈ lightRows A) : ∃ c, rowSupport A i = {c} := by
  rw [mem_lightRows A i] at hi
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hi
  exact ⟨c, hc⟩

theorem unitColumns_card (hinc : RowsIncomparable A) :
    (unitColumns A).card = (lightRows A).card := by
  classical
  rw [unitColumns]
  have hinj : ∀ i ∈ lightRows A, ∀ j ∈ lightRows A, rowSupport A i = rowSupport A j → i = j := by
    intro i _ j _ h
    exact rowSupport_injective hinc h
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun i hi => (mem_lightRows A i).mp hi)]
    simp
  · intro i hi j hj hij
    show Disjoint (rowSupport A i) (rowSupport A j)
    rw [Finset.disjoint_left]
    intro c hci hcj
    apply hij
    obtain ⟨ci, hci'⟩ := light_row_singleton (show i ∈ lightRows A from hi)
    obtain ⟨cj, hcj'⟩ := light_row_singleton (show j ∈ lightRows A from hj)
    rw [hci'] at hci; rw [hcj'] at hcj
    rw [Finset.mem_singleton] at hci hcj
    subst hci; subst hcj
    exact hinj i hi j hj (by rw [hci', hcj'])

end Counting
end Circuit
end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting

variable {nc nr : ℕ}

/-- The single column of a `B0` support. -/
noncomputable def B0col {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    (S : { S // S ∈ B0 hbin hρ }) : Fin nc :=
  (Finset.card_eq_one.mp (B0_card_eq_one hbin hρ S.2)).choose

theorem B0col_spec {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    (S : { S // S ∈ B0 hbin hρ }) : (S.1 = {B0col hbin hρ S}) :=
  (Finset.card_eq_one.mp (B0_card_eq_one hbin hρ S.2)).choose_spec

/-- A `B0` column is not the private unit column of any light row. -/
theorem B0col_not_unit {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    (S : { S // S ∈ B0 hbin hρ }) : B0col hbin hρ S ∉ unitColumns A := by
  intro hmem
  rw [unitColumns, Finset.mem_biUnion] at hmem
  obtain ⟨i, hi, hci⟩ := hmem
  have hi1 : (rowSupport A i).card = 1 := (mem_lightRows A i).mp hi
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hi1
  rw [hc, Finset.mem_singleton] at hci
  -- B0 support S = {B0col}, and S ⊆ rowSupport A k with heavy k
  obtain ⟨k, hk2, hSk⟩ := B0_exists_heavy hbin hρ S.2
  have hcol : B0col hbin hρ S ∈ rowSupport A k := by
    apply hSk
    rw [B0col_spec hbin hρ S]; simp
  -- hci : B0col S = c, so c ∈ rowSupport A k
  have hcol' : c ∈ rowSupport A k := hci ▸ hcol
  have hpriv := unit_column_private hinc hc k (by rintro rfl; omega)
  rw [mem_rowSupport] at hcol'
  rw [hpriv] at hcol'
  exact absurd hcol' (by simp)

theorem B0col_inj {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    Function.Injective (B0col (A := A) hbin hρ) := by
  intro S T h
  apply Subtype.ext
  rw [B0col_spec hbin hρ S, B0col_spec hbin hρ T, h]

theorem B0_card_le {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A) (hbin : C.IsBinary)
    (hρ : ∀ i, C.repr (ρ i) = A i) :
    (B0 hbin hρ).card ≤ nc - (lightRows A).card := by
  classical
  have hmap : ∀ S : { S // S ∈ B0 hbin hρ }, B0col hbin hρ S ∈
      (Finset.univ \ unitColumns A) := by
    intro S
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, B0col_not_unit hinc hbin hρ S⟩
  have hinj : Set.InjOn (B0col (A := A) hbin hρ) ↑(Finset.univ : Finset { S // S ∈ B0 hbin hρ }) :=
    fun a _ b _ hab => B0col_inj hbin hρ hab
  have hle := Finset.card_le_card_of_injOn (B0col (A := A) hbin hρ) (by
    intro S hS; exact hmap S) hinj
  -- hle : (Finset.univ : Finset {S // S ∈ B0}).card ≤ (univ \ unitColumns).card
  rw [Finset.card_univ, Fintype.card_coe] at hle
  rw [Finset.card_sdiff] at hle
  rw [Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    unitColumns_card hinc] at hle
  exact hle

end Counting
end Circuit
end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting

variable {nc nr : ℕ}

/-- A `B1` support is realised as the support of some non-input vertex. -/
theorem B1_realized {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    {S : Finset (Fin nc)} (hS : S ∈ B1 hbin hρ) :
    ∃ t : Fin (C.N - nc), C.support (C.idx t) = S := by
  classical
  rw [B1, Finset.mem_filter, operandSupports, Finset.mem_biUnion] at hS
  obtain ⟨⟨i, _, hSi⟩, h2⟩ := hS
  have hi2 : 2 ≤ (rowSupport A i).card := by
    by_contra hc
    rw [dite_eq_right hc] at hSi; simp at hSi
  rw [dite_eq_left hi2] at hSi
  rw [Finset.mem_insert, Finset.mem_singleton] at hSi
  -- S is support of opW .1 or .2, a non-input vertex (support card ≥ 2)
  rcases hSi with rfl | rfl
  · have hnu : ¬ (opW hbin hρ i hi2).1.1 < nc := by
      intro hlt
      have hin : (opW hbin hρ i hi2).1 = C.inputVertex ⟨_, hlt⟩ := Fin.ext rfl
      rw [hin, support_input] at h2; simp at h2
    exact ⟨C.tIdx _ hnu, by rw [C.idx_tIdx hnu]⟩
  · have hnu : ¬ (opW hbin hρ i hi2).2.1 < nc := by
      intro hlt
      have hin : (opW hbin hρ i hi2).2 = C.inputVertex ⟨_, hlt⟩ := Fin.ext rfl
      rw [hin, support_input] at h2; simp at h2
    exact ⟨C.tIdx _ hnu, by rw [C.idx_tIdx hnu]⟩

/-- `B1` supports never equal a row support (strictly smaller than some heavy row). -/
theorem B1_ne_rowSupport {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    {S : Finset (Fin nc)} (hS : S ∈ B1 hbin hρ) (j : Fin nr) : S ≠ rowSupport A j := by
  classical
  rw [B1, Finset.mem_filter, operandSupports, Finset.mem_biUnion] at hS
  obtain ⟨⟨i, _, hSi⟩, _⟩ := hS
  have hi2 : 2 ≤ (rowSupport A i).card := by
    by_contra hc
    rw [dite_eq_right hc] at hSi; simp at hSi
  rw [dite_eq_left hi2] at hSi
  rw [Finset.mem_insert, Finset.mem_singleton] at hSi
  intro hrow
  -- S is support op1 or op2, both ⊂ rowSupport i
  have hproper : S ⊂ rowSupport A i := by
    rcases hSi with rfl | rfl
    · exact (opW_spec hbin hρ i hi2).2.1
    · exact (opW_spec hbin hρ i hi2).2.2.1
  rw [hrow] at hproper
  -- now hproper : rowSupport A j ⊂ rowSupport A i, so A j ≤ A i and j ≠ i
  have hle : A j ≤ A i := le_of_rowSupport_subset A hproper.subset
  by_cases hji : j = i
  · subst hji; exact hproper.ne rfl
  · exact hinc j i hji hle

end Counting
end Circuit
end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting

variable {nc nr : ℕ}

/-- The minimal gate realising a support. -/
noncomputable def minGateOf (C : Circuit nc) (S : Finset (Fin nc))
    (hS : ∃ t : Fin (C.N - nc), C.support (C.idx t) = S) : Fin (C.N - nc) :=
  Fin.find (p := fun t => C.support (C.idx t) = S) hS

theorem minGateOf_spec (C : Circuit nc) (S : Finset (Fin nc))
    (hS : ∃ t : Fin (C.N - nc), C.support (C.idx t) = S) :
    C.support (C.idx (minGateOf C S hS)) = S :=
  Fin.find_spec (p := fun t => C.support (C.idx t) = S) _

/-- The map `heavyRows ⊕ B1 → gates`. -/
noncomputable def gateMap {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    ((heavyRows A) ⊕ { S // S ∈ B1 hbin hρ }) → Fin (C.N - nc)
  | Sum.inl i => rowGate hρ i.1 ((mem_heavyRows A i.1).mp i.2)
  | Sum.inr S => minGateOf C S.1 (B1_realized hbin hρ S.2)

theorem gateMap_inj {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    Function.Injective (gateMap (nc := nc) hbin hρ) := by
  intro x y hxy
  rcases x with ⟨i, hi⟩ | ⟨S, hS⟩ <;> rcases y with ⟨j, hj⟩ | ⟨T, hT⟩
  · -- row gate i = row gate j -> supports equal -> i = j
    simp only [gateMap] at hxy
    have hi2 : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp hi
    have hj2 : 2 ≤ (rowSupport A j).card := (mem_heavyRows A j).mp hj
    have hsupp_i := rowGate_spec hρ i hi2
    have hsupp_j := rowGate_spec hρ j hj2
    have : rowSupport A i = rowSupport A j := by
      rw [← hsupp_i, ← hsupp_j, hxy]
    have hij : i = j := rowSupport_injective hinc this
    subst hij; rfl
  · -- row gate i = minGate T ; minGate T support = T, rowGate i support = rowSupport i, so T = rowSupport i
    exfalso
    simp only [gateMap] at hxy
    have hi2 : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp hi
    have hrow := rowGate_spec hρ i hi2
    have hmin := minGateOf_spec C T (B1_realized hbin hρ hT)
    have : T = rowSupport A i := by rw [← hmin, ← hrow, hxy]
    exact B1_ne_rowSupport hinc hbin hρ hT i this
  · exfalso
    simp only [gateMap] at hxy
    have hj2 : 2 ≤ (rowSupport A j).card := (mem_heavyRows A j).mp hj
    have hrow := rowGate_spec hρ j hj2
    have hmin := minGateOf_spec C S (B1_realized hbin hρ hS)
    have : S = rowSupport A j := by rw [← hmin, ← hrow, hxy]
    exact B1_ne_rowSupport hinc hbin hρ hS j this
  · -- both minGates ; equal gates -> equal supports -> S = T
    simp only [gateMap] at hxy
    have hminS := minGateOf_spec C S (B1_realized hbin hρ hS)
    have hminT := minGateOf_spec C T (B1_realized hbin hρ hT)
    have : S = T := by rw [← hminS, ← hminT, hxy]
    subst this; rfl

theorem heavy_add_B1_le_gates {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    (heavyRows A).card + (B1 hbin hρ).card ≤ C.N - nc := by
  classical
  have hinj := gateMap_inj hinc hbin hρ
  have hcard := Fintype.card_le_of_injective (gateMap (nc := nc) hbin hρ) hinj
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hcard
  rw [Fintype.card_coe] at hcard
  exact hcard

end Counting
end Circuit
end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit

variable {n : ℕ}

def dg (C : Circuit n) (t : Fin (C.N - n)) : ℕ := (C.preds t).length - 1
theorem sum_dg (C : Circuit n) : (∑ t : Fin (C.N - n), C.dg t) = C.equivComplexity := by
  rw [Circuit.equivComplexity_eq_sum]; rfl
theorem dg_add_one (C : Circuit n) (t : Fin (C.N - n)) : C.dg t + 1 = (C.preds t).length := by
  unfold dg; have := C.reduced t; omega
abbrev BW (C : Circuit n) : ℕ := n + C.equivComplexity
def gcostk (C : Circuit n) (k : ℕ) : ℕ := if h : k < C.N - n then (C.preds ⟨k,h⟩).length - 1 else 0
noncomputable def off (C : Circuit n) (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, gcostk C j
theorem off_succ (C : Circuit n) (k : ℕ) : off C (k+1) = off C k + gcostk C k := by
  unfold off; rw [Finset.sum_range_succ]
theorem off_total (C : Circuit n) : off C (C.N - n) = C.equivComplexity := by
  have hsum : (∑ j ∈ Finset.range (C.N - n), gcostk C j)
      = ∑ t : Fin (C.N - n), ((C.preds t).length - 1) := by
    calc (∑ j ∈ Finset.range (C.N - n), gcostk C j)
        = ∑ t : Fin (C.N - n), gcostk C (t:ℕ) := Finset.sum_range _
      _ = ∑ t : Fin (C.N - n), ((C.preds t).length - 1) := by
          apply Finset.sum_congr rfl; intro t _; rw [gcostk, dite_eq_left t.2, Fin.eta]
  unfold off; rw [hsum, Circuit.equivComplexity_eq_sum]
theorem off_mono (C : Circuit n) {a b : ℕ} (h : a ≤ b) : off C a ≤ off C b := by
  unfold off; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun x _ _ => Nat.zero_le _)

-- gcostk C t.1 = dg t and off (t+1) = off t + dg t
theorem off_succ_dg (C : Circuit n) (t : Fin (C.N - n)) : off C (t.1+1) = off C t.1 + C.dg t := by
  rw [off_succ]; congr 1; unfold gcostk dg; rw [dite_eq_left t.2]

-- offset monotonic with t: off C t'.1 + dg t' <= off C t.1 when t' < t (as fins)
theorem off_add_dg_le (C : Circuit n) {t' t : Fin (C.N - n)} (h : t' < t) :
    off C t'.1 + C.dg t' ≤ off C t.1 := by
  have h1 : off C (t'.1 + 1) ≤ off C t.1 := off_mono C (by omega)
  rwa [off_succ_dg] at h1

noncomputable def cidx (C : Circuit n) (t : Fin (C.N - n)) (i : Fin (C.dg t)) : Fin (C.BW) :=
  ⟨n + off C t.1 + i.1, by
    have hi : i.1 < C.dg t := i.2
    have hs := off_succ_dg C t
    have hmono : off C (t.1+1) ≤ off C (C.N - n) := off_mono C (by have := t.2; omega)
    rw [hs] at hmono; rw [off_total] at hmono
    simp only [BW]; omega⟩

theorem cidx_val (C : Circuit n) (t : Fin (C.N - n)) (i : Fin (C.dg t)) :
    (C.cidx t i).1 = n + off C t.1 + i.1 := rfl

theorem cidx_inj (C : Circuit n) {t t' : Fin (C.N - n)} {i : Fin (C.dg t)} {i' : Fin (C.dg t')}
    (h : C.cidx t i = C.cidx t' i') : t = t' ∧ i.1 = i'.1 := by
  rw [Fin.ext_iff, cidx_val, cidx_val] at h
  -- n + off t + i = n + off t' + i'
  have hoff : off C t.1 + i.1 = off C t'.1 + i'.1 := by omega
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · exfalso
    have hle := off_add_dg_le C hlt  -- off t + dg t ≤ off t'
    have : off C t.1 + i.1 < off C t'.1 := by omega
    omega
  · subst heq; exact ⟨rfl, by omega⟩
  · exfalso
    have hle := off_add_dg_le C hgt
    have : off C t'.1 + i'.1 < off C t.1 := by omega
    omega


end Circuit
end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit

variable {n : ℕ}

/-- Map an original vertex to its counterpart in the binarized circuit: inputs are fixed, a gate is
mapped to the last gate of its binary chain (fan-in-`1` gates are skipped to their predecessor). -/
noncomputable def rootOf (C : Circuit n) (v : Fin C.N) : Fin (C.BW) :=
  if h : v.1 < n then ⟨v.1, by simp only [BW]; omega⟩
  else
    let t := C.tIdx v h
    if hd : C.dg t = 0 then rootOf C ((C.preds t).get ⟨0, C.reduced t⟩)
    else C.cidx t ⟨C.dg t - 1, by omega⟩
termination_by v.1
decreasing_by
  show ((C.preds (C.tIdx v h)).get ⟨0, C.reduced (C.tIdx v h)⟩).1 < v.1
  have ha := C.acyclic (C.tIdx v h) ((C.preds (C.tIdx v h)).get ⟨0, C.reduced (C.tIdx v h)⟩)
    (List.get_mem _ _)
  have hv2 := congrArg Fin.val (C.idx_tIdx h)
  simp only [Circuit.idx, Fin.val_mk] at hv2
  omega

theorem rootOf_input_val (C : Circuit n) (j : Fin n) :
    (C.rootOf (C.inputVertex j)).1 = j.1 := by
  rw [rootOf]
  have h : (C.inputVertex j).1 < n := j.2
  rw [dite_eq_left h]
  rfl

/-- Predecessor list of the `i`-th binary gate in the chain expanding gate `t`: the first gate ORs
the first two operands, later gates OR the previous chain gate with the next operand. -/
noncomputable def chainPreds (C : Circuit n) (t : Fin (C.N - n)) (i : Fin (C.dg t)) :
    List (Fin (C.BW)) :=
  if (i : ℕ) = 0 then
    [ C.rootOf ((C.preds t).get ⟨0, by have := C.dg_add_one t; omega⟩),
      C.rootOf ((C.preds t).get ⟨1, by have := C.dg_add_one t; have := i.2; omega⟩) ]
  else
    [ C.cidx t ⟨(i : ℕ) - 1, by have := i.2; omega⟩,
      C.rootOf ((C.preds t).get ⟨(i : ℕ) + 1, by have := C.dg_add_one t; have := i.2; omega⟩) ]

theorem chainPreds_length (C : Circuit n) (t : Fin (C.N - n)) (i : Fin (C.dg t)) :
    (C.chainPreds t i).length = 2 := by
  unfold chainPreds; split <;> simp

end Circuit
end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
variable {n : ℕ}

theorem BW_sub (C : Circuit n) : C.BW - n = C.equivComplexity := by simp only [BW]; omega
noncomputable def cidxNI (C : Circuit n) (t : Fin (C.N - n)) (i : Fin (C.dg t)) : Fin (C.BW - n) :=
  ⟨off C t.1 + i.1, by
    have hi : i.1 < C.dg t := i.2
    have hs := off_succ_dg C t
    have hmono : off C (t.1+1) ≤ off C (C.N - n) := off_mono C (by have := t.2; omega)
    rw [hs] at hmono; rw [off_total] at hmono; rw [C.BW_sub]; omega⟩
theorem cidxNI_val' (C : Circuit n) (t : Fin (C.N - n)) (i : Fin (C.dg t)) :
    (C.cidxNI t i).1 = off C t.1 + i.1 := rfl
theorem cidxNI_inj (C : Circuit n) :
    Function.Injective (fun p : (t : Fin (C.N - n)) × Fin (C.dg t) => C.cidxNI p.1 p.2) := by
  rintro ⟨t,i⟩ ⟨t',i'⟩ h
  have hi := cidxNI_val' C t i; have hi' := cidxNI_val' C t' i'
  have hval : (C.cidxNI t i).1 = (C.cidxNI t' i').1 := congrArg Fin.val h
  rw [hi, hi'] at hval
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · exfalso; have := off_add_dg_le C hlt; omega
  · subst heq; have hii : i = i' := Fin.ext (by omega); subst hii; rfl
  · exfalso; have := off_add_dg_le C hgt; omega
theorem card_sigma (C : Circuit n) :
    Fintype.card ((t : Fin (C.N - n)) × Fin (C.dg t)) = C.BW - n := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; rw [C.sum_dg, C.BW_sub]

noncomputable def sigEquiv (C : Circuit n) :
    ((t : Fin (C.N - n)) × Fin (C.dg t)) ≃ Fin (C.BW - n) :=
  Equiv.ofBijective (fun p => C.cidxNI p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨C.cidxNI_inj, by rw [C.card_sigma, Fintype.card_fin]⟩)

theorem sigEquiv_apply (C : Circuit n) (p : (t : Fin (C.N - n)) × Fin (C.dg t)) :
    C.sigEquiv p = C.cidxNI p.1 p.2 := rfl


end Circuit
end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
variable {n : ℕ}

theorem rootOf_lt (C : Circuit n) (t : Fin (C.N - n)) :
    ∀ v : Fin C.N, v.1 < n + t.1 → (C.rootOf v).1 < n + off C t.1 := by
  intro v
  induction hv : v.1 using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    intro hlt
    rw [rootOf]
    by_cases hin : v.1 < n
    · rw [dite_eq_left hin]; simp only; omega
    · rw [dite_eq_right hin]
      set t0 := C.tIdx v hin with ht0
      have hvidx : v = C.idx t0 := (C.idx_tIdx hin).symm
      have hvval : v.1 = n + t0.1 := by rw [hvidx]; rfl
      have ht0lt : t0.1 < t.1 := by omega
      by_cases hd : C.dg t0 = 0
      · rw [dite_eq_left hd]
        have hkv : ((C.preds t0).get ⟨0, C.reduced t0⟩).1 < n + t.1 := by
          have ha := C.acyclic t0 ((C.preds t0).get ⟨0, C.reduced t0⟩) (List.get_mem _ _); omega
        have hpv : ((C.preds t0).get ⟨0, C.reduced t0⟩).1 < k := by
          have ha := C.acyclic t0 ((C.preds t0).get ⟨0, C.reduced t0⟩) (List.get_mem _ _); omega
        exact ih _ hpv _ rfl hkv
      · rw [dite_eq_right hd]
        have hcidx : (C.cidx t0 ⟨C.dg t0 - 1, by omega⟩).1 = n + off C t0.1 + (C.dg t0 - 1) := cidx_val C t0 _
        rw [hcidx]
        have hle : off C t0.1 + C.dg t0 ≤ off C t.1 := off_add_dg_le C (show t0 < t from ht0lt)
        omega

-- chainPreds entry .1 < n + (off t + i)
theorem chainPreds_lt (C : Circuit n) (t : Fin (C.N - n)) (i : Fin (C.dg t)) :
    ∀ u ∈ C.chainPreds t i, u.1 < n + off C t.1 + i.1 := by
  intro u hu
  unfold chainPreds at hu
  by_cases h0 : (i:ℕ) = 0
  · simp only [h0, ite_true] at hu
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl
    · have h := rootOf_lt C t ((C.preds t).get ⟨0, by have := C.dg_add_one t; omega⟩)
        (by have ha := C.acyclic t ((C.preds t).get ⟨0, by have := C.dg_add_one t; omega⟩) (List.get_mem _ _); omega)
      omega
    · have h := rootOf_lt C t ((C.preds t).get ⟨1, by have := C.dg_add_one t; have := i.2; omega⟩)
        (by have ha := C.acyclic t ((C.preds t).get ⟨1, by have := C.dg_add_one t; have := i.2; omega⟩) (List.get_mem _ _); omega)
      omega
  · simp only [h0, ite_false] at hu
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl
    · -- u = cidx t (i-1), val = n+off t + (i-1)
      have hi1 : 1 ≤ (i:ℕ) := by omega
      rw [cidx_val]
      have : ((⟨(i:ℕ)-1, by omega⟩ : Fin (C.dg t)) : ℕ) = (i:ℕ) - 1 := rfl
      rw [this]; omega
    · have h := rootOf_lt C t ((C.preds t).get ⟨(i:ℕ)+1, by have := C.dg_add_one t; have := i.2; omega⟩)
        (by have ha := C.acyclic t ((C.preds t).get ⟨(i:ℕ)+1, by have := C.dg_add_one t; have := i.2; omega⟩) (List.get_mem _ _); omega)
      omega


end Circuit
end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
variable {n : ℕ}

noncomputable def binar (C : Circuit n) : Circuit n where
  N := C.BW
  hN := by simp only [BW]; omega
  preds := fun g => C.chainPreds (C.sigEquiv.symm g).1 (C.sigEquiv.symm g).2
  acyclic := by
    intro g u hu
    set p := C.sigEquiv.symm g with hp
    have hg : C.sigEquiv p = g := C.sigEquiv.apply_symm_apply g
    have hgv : g.1 = (C.cidxNI p.1 p.2).1 := by rw [← hg]; rfl
    have hlt := chainPreds_lt C p.1 p.2 u (by rwa [hp])
    rw [hgv, cidxNI_val']; omega
  reduced := by
    intro g
    have hl := chainPreds_length C (C.sigEquiv.symm g).1 (C.sigEquiv.symm g).2
    show 0 < (C.chainPreds (C.sigEquiv.symm g).1 (C.sigEquiv.symm g).2).length
    omega
theorem binar_preds_eq (C : Circuit n) (t : Fin (C.N - n)) (i : Fin (C.dg t)) :
    (C.binar).preds (C.sigEquiv ⟨t, i⟩) = C.chainPreds t i := by
  show C.chainPreds (C.sigEquiv.symm (C.sigEquiv ⟨t,i⟩)).1 (C.sigEquiv.symm (C.sigEquiv ⟨t,i⟩)).2 = _
  rw [C.sigEquiv.symm_apply_apply]
theorem binar_idx_eq (C : Circuit n) (t : Fin (C.N - n)) (i : Fin (C.dg t)) :
    (C.binar).idx (C.sigEquiv ⟨t, i⟩) = C.cidx t i := by
  apply Fin.ext
  simp only [Circuit.idx, cidx_val, sigEquiv_apply]; have := cidxNI_val' C t i; omega
theorem binar_support_gate (C : Circuit n) (t : Fin (C.N - n)) (i : Fin (C.dg t)) :
    (C.binar).support (C.cidx t i) =
      ((C.chainPreds t i).toFinset).biUnion (fun u => (C.binar).support u) := by
  have h := support_eq_biUnion (C.binar) (C.sigEquiv ⟨t, i⟩)
  rw [binar_idx_eq] at h; rw [h]; rw [binar_preds_eq]; rfl

-- rootOf maps preds into vertices; get support in binar.
-- KEY: rootOf's support equals original, proven by strong induction. But we state it as: for
-- predecessor w of t (w.1 < n+t.1), (binar C).support (rootOf w) = C.support w, GIVEN as hypothesis.

-- chain support invariant, given hroot for all smaller vertices.
theorem chain_support (C : Circuit n) (t : Fin (C.N - n))
    (hroot : ∀ w : Fin C.N, w.1 < n + t.1 →
      (C.binar).support (C.rootOf w) = C.support w)
    (i : Fin (C.dg t)) :
      (C.binar).support (C.cidx t i) =
        (Finset.range (i.1 + 2)).biUnion (fun k =>
          if hk : k < (C.preds t).length then C.support ((C.preds t).get ⟨k, hk⟩) else ∅) := by
  have key : ∀ k, ∀ (hk : k < C.dg t),
      (C.binar).support (C.cidx t ⟨k, hk⟩) =
        (Finset.range (k + 2)).biUnion (fun j =>
          if hj : j < (C.preds t).length then C.support ((C.preds t).get ⟨j, hj⟩) else ∅) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        rw [binar_support_gate]
        have hcp : C.chainPreds t ⟨0, hk⟩ = [C.rootOf ((C.preds t).get ⟨0, by have := C.dg_add_one t; omega⟩),
          C.rootOf ((C.preds t).get ⟨1, by have := C.dg_add_one t; omega⟩)] := by
          unfold chainPreds; rw [ite_eq_left rfl]
        rw [hcp, List.toFinset_cons, List.toFinset_cons, List.toFinset_nil]
        rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_empty, Finset.union_empty]
        have hlt0 : ((C.preds t).get ⟨0, by have := C.dg_add_one t; omega⟩).1 < n + t.1 :=
          C.acyclic t _ (List.get_mem (C.preds t) ⟨0, by have := C.dg_add_one t; omega⟩)
        have hlt1 : ((C.preds t).get ⟨1, by have := C.dg_add_one t; omega⟩).1 < n + t.1 :=
          C.acyclic t _ (List.get_mem (C.preds t) ⟨1, by have := C.dg_add_one t; omega⟩)
        rw [hroot _ hlt0, hroot _ hlt1]
        rw [show (Finset.range (0 + 2)) = {0, 1} from by ext x; simp [Finset.mem_range]; omega]
        rw [show ({0,1} : Finset ℕ) = insert 0 {1} from rfl]
        rw [Finset.biUnion_insert, Finset.singleton_biUnion]
        congr 1
        · rw [dite_eq_left (by have := C.dg_add_one t; omega)]
        · rw [dite_eq_left (by have := C.dg_add_one t; omega)]
      · rw [binar_support_gate]
        have hcp : C.chainPreds t ⟨k, hk⟩ = [C.cidx t ⟨k-1, by omega⟩,
          C.rootOf ((C.preds t).get ⟨k+1, by have := C.dg_add_one t; omega⟩)] := by
          unfold chainPreds
          rw [ite_eq_right (by simp only; omega)]
        rw [hcp, List.toFinset_cons, List.toFinset_cons, List.toFinset_nil]
        rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_empty, Finset.union_empty]
        have hltk : ((C.preds t).get ⟨k+1, by have := C.dg_add_one t; omega⟩).1 < n + t.1 :=
          C.acyclic t _ (List.get_mem (C.preds t) ⟨k+1, by have := C.dg_add_one t; omega⟩)
        have hltk1 : k - 1 < k := by omega
        have hltkd : k - 1 < C.dg t := by omega
        rw [ih (k-1) hltk1 hltkd, hroot _ hltk]
        have hkr : (Finset.range (k + 2)) = insert (k+1) (Finset.range (k - 1 + 2)) := by
          rw [show k + 2 = (k - 1 + 2) + 1 from by omega, Finset.range_add_one]
          congr 1; omega
        rw [hkr, Finset.biUnion_insert]
        rw [dite_eq_left (by have := C.dg_add_one t; omega)]
        exact Finset.union_comm _ _
  exact key i.1 i.2
theorem C_support_of_input (C : Circuit n) (v : Fin C.N) (h : v.1 < n) :
    C.support v = {(⟨v.1, h⟩ : Fin n)} := by
  ext x; rw [mem_support, Finset.mem_singleton]
  constructor
  · intro hx
    have : v = C.inputVertex ⟨v.1, h⟩ := Fin.ext rfl
    rw [this] at hx
    have := C.reach_eq_of_input hx
    exact Fin.ext (by have := congrArg Fin.val this; simpa [Circuit.inputVertex] using this)
  · intro hx
    have hv : v = C.inputVertex ⟨v.1, h⟩ := Fin.ext rfl
    rw [hv, show x = ⟨v.1, h⟩ from hx]; exact C.reach_refl _


theorem get_zero_eq_of_eq_singleton {α : Type*} (l : List α) (hr : 0 < l.length) (u : α)
    (h : l = [u]) : l.get ⟨0, hr⟩ = u := by subst h; rfl

theorem reach_input_of_val_eq (C : Circuit n) (x : Fin n) (b : Fin C.N)
    (hb : b.1 < n) (hval : b.1 = x.1) : C.Reach (C.inputVertex x) b := by
  have hb' : b = C.inputVertex ⟨b.1, hb⟩ := Fin.ext rfl
  rw [hb']
  rw [show (⟨b.1, hb⟩ : Fin n) = x from Fin.ext hval]
  exact C.reach_refl _

theorem reach_eq_of_input' (C : Circuit n) {a b : Fin C.N} (hb : b.1 < n) (h : C.Reach a b) :
    a = b := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨c, _, hstep⟩
  · rfl
  · exact absurd hstep (C.no_edge_into_small hb)

theorem root_support (C : Circuit n) (v : Fin C.N) :
    (C.binar).support (C.rootOf v) = C.support v := by
  induction hv : v.1 using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rw [rootOf]
    by_cases hin : v.1 < n
    · rw [dite_eq_left hin]
      apply Finset.ext; intro x
      simp only [Circuit.support, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hR
        have he := reach_eq_of_input' (C.binar) (by simpa using hin) hR
        have hv2 := congrArg (fun w : Fin (C.binar).N => w.1) he
        simp only [Circuit.inputVertex, Fin.val_mk] at hv2
        have hb : v = C.inputVertex ⟨v.1, hin⟩ := Fin.ext rfl
        rw [hb, C.reach_inputVertex]; exact Fin.ext hv2
      · intro hR
        have hb : v = C.inputVertex ⟨v.1, hin⟩ := Fin.ext rfl
        rw [hb, C.reach_inputVertex] at hR
        have hv2 : x.1 = v.1 := by rw [hR]
        apply reach_input_of_val_eq (C.binar) x _ (by simpa using hin)
        show (⟨v.1, _⟩ : Fin (C.binar).N).1 = x.1
        simp only [Fin.val_mk]; exact hv2.symm
    · rw [dite_eq_right hin]
      set t := C.tIdx v hin with ht
      have hvidx : v = C.idx t := (C.idx_tIdx hin).symm
      have hvval : v.1 = n + t.1 := by rw [hvidx]; rfl
      by_cases hd : C.dg t = 0
      · rw [dite_eq_left hd]
        have hpe : ((C.preds t).get ⟨0, C.reduced t⟩).1 < k := by
          have ha := C.acyclic t ((C.preds t).get ⟨0, C.reduced t⟩) (List.get_mem _ _); omega
        have hrec := ih _ hpe ((C.preds t).get ⟨0, C.reduced t⟩) rfl
        have hlen : (C.preds t).length = 1 := by unfold dg at hd; have := C.reduced t; omega
        obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp hlen
        rw [hrec, hvidx]
        have hget : (C.preds t).get ⟨0, C.reduced t⟩ = u :=
          get_zero_eq_of_eq_singleton (C.preds t) (C.reduced t) u hu
        rw [support_eq_biUnion]
        have hts : ((C.preds t).toFinset).biUnion (fun u => C.support u) = C.support u := by
          rw [hu, List.toFinset_cons, List.toFinset_nil, Finset.biUnion_insert, Finset.biUnion_empty, Finset.union_empty]
        rw [hts, hget]
      · rw [dite_eq_right hd]
        have hpos : 0 < C.dg t := by omega
        have hroot : ∀ w : Fin C.N, w.1 < n + t.1 → (C.binar).support (C.rootOf w) = C.support w := by
          intro w hw; exact ih w.1 (by omega) w rfl
        have hcs := chain_support C t hroot ⟨C.dg t - 1, by omega⟩
        rw [show (C.binar).support (C.cidx t ⟨C.dg t - 1, by omega⟩) = _ from hcs]
        rw [show C.support v = ((C.preds t).toFinset).biUnion (fun u => C.support u) from by
          rw [hvidx, support_eq_biUnion]]
        apply Finset.ext; intro j
        rw [Finset.mem_biUnion, Finset.mem_biUnion]
        constructor
        · rintro ⟨kk, hkk, hmem⟩
          rw [Finset.mem_range] at hkk
          by_cases hkj : kk < (C.preds t).length
          · rw [dite_eq_left hkj] at hmem
            exact ⟨(C.preds t).get ⟨kk, hkj⟩, List.mem_toFinset.mpr (List.get_mem _ _), hmem⟩
          · rw [dite_eq_right hkj] at hmem; simp at hmem
        · rintro ⟨u, hu, hmem⟩
          rw [List.mem_toFinset] at hu
          obtain ⟨kk, hkk⟩ := List.get_of_mem hu
          refine ⟨kk.1, by rw [Finset.mem_range]; have hk := kk.2; have h1 := C.dg_add_one t; have h3 := hpos; rw [show C.dg t - 1 + 2 = C.dg t + 1 from by omega]; omega, ?_⟩
          rw [dite_eq_left kk.2]
          show j ∈ C.support ((C.preds t).get kk)
          rw [hkk]; exact hmem


end Circuit
end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
variable {n : ℕ}

-- binar is binary
theorem binar_isBinary (C : Circuit n) : (C.binar).IsBinary := fun g => by
  rw [show (C.binar).preds g = C.chainPreds (C.sigEquiv.symm g).1 (C.sigEquiv.symm g).2 from rfl]
  exact chainPreds_length C _ _

-- binar complexity = equivComplexity C  (N - n = BW - n = equivComplexity)
theorem binar_complexity (C : Circuit n) : (C.binar).complexity = C.equivComplexity := by
  show C.BW - n = C.equivComplexity
  simp only [BW]; omega

-- binar computes the same matrix
theorem binar_computes {m : ℕ} (C : Circuit n) (A : BMat m n) (hC : Computes C A) :
    Computes (C.binar) A := by
  obtain ⟨ρ, hρ⟩ := exists_repr_of_computes C A hC
  intro i
  refine ⟨C.rootOf (ρ i), ?_⟩
  funext j
  show (C.binar).repr (C.rootOf (ρ i)) j = A i j
  apply Bool.eq_iff_iff.mpr
  rw [show ((C.binar).repr (C.rootOf (ρ i)) j = true) ↔ _ from repr_eq_true_iff (C.binar) (C.rootOf (ρ i)) j]
  have hbin : (C.binar).support (C.rootOf (ρ i)) = C.support (ρ i) := root_support C (ρ i)
  have hA : C.support (ρ i) = rowSupport A i := (repr_eq_iff C A i (ρ i)).mp (hρ i)
  rw [hbin, hA, mem_rowSupport]

end Circuit
end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Extract

variable {n : ℕ}

/-- The two argument wires of a line. -/
def arg0 {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc) : Wire n gc :=
  (p.lines g).wires (Fin.cast (signature_arity (p.lines g).op).symm 0)
def arg1 {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc) : Wire n gc :=
  (p.lines g).wires (Fin.cast (signature_arity (p.lines g).op).symm 1)

/-- The Boolean value carried by a wire at input `x`. -/
def pval {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (w : Wire n gc)
    (x : Fin n → Bool) : Bool := p.trace interp x w

@[simp] theorem pval_input {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (j : Fin n) (x : Fin n → Bool) : pval p (Wire.input j) x = x j := rfl

theorem pval_gate {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (x : Fin n → Bool) :
    pval p (Wire.gate g) x = interp ((p.lines g).op) (fun k => pval p ((p.lines g).wires k) x) := by
  unfold pval
  rw [show p.trace interp x (Wire.gate g) = p.eval interp x g from rfl]
  rw [← Program.lines_eval, Cslib.Circuits.Line.eval]; rfl

/-- Which of the two gate kinds a `Bool` flag selects. -/
def isOrG : GateOp → Bool | .and => false | .or => true

theorem isOrG_iff {gc : ℕ} (l : Cslib.Circuits.Line signature n gc) :
    isOrG l.op = true ↔ l.op = GateOp.or := by
  constructor
  · intro h; cases hl : l.op with
    | and => simp [hl, isOrG] at h
    | or => rfl
  · intro h; rw [h]; rfl

theorem isOrG_false {gc : ℕ} (l : Cslib.Circuits.Line signature n gc) (h : ¬ isOrG l.op = true) :
    l.op = GateOp.and := by
  cases hl : l.op with
  | and => rfl
  | or => simp [hl, isOrG] at h

theorem interp_eq (op : signature.Op) (args : Fin (signature.Arity op) → Bool) :
    interp op args = (if isOrG op then
      (args (Fin.cast (signature_arity op).symm 0) || args (Fin.cast (signature_arity op).symm 1))
     else
      (args (Fin.cast (signature_arity op).symm 0) && args (Fin.cast (signature_arity op).symm 1))) := by
  cases op with
  | and => rfl
  | or => rfl

theorem pval_gate_or {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (h : (p.lines g).op = GateOp.or) (x : Fin n → Bool) :
    pval p (Wire.gate g) x = (pval p (arg0 p g) x || pval p (arg1 p g) x) := by
  rw [pval_gate, interp_eq, if_pos (by rw [h]; rfl)]; rfl

theorem pval_gate_and {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (h : (p.lines g).op = GateOp.and) (x : Fin n → Bool) :
    pval p (Wire.gate g) x = (pval p (arg0 p g) x && pval p (arg1 p g) x) := by
  rw [pval_gate, interp_eq, if_neg (by rw [h]; simp [isOrG])]; rfl

/-- A line at gate `g` (in the final wire namespace) only reads gates `< g`. -/
theorem lines_gate_lt {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (k : Fin (signature.Arity (p.lines g).op)) (h : Fin gc)
    (hw : (p.lines g).wires k = (Wire.gate h : Wire n gc)) : h.val < g.val := by
  induction p with
  | empty => exact Fin.elim0 g
  | @gate gc q line ih =>
    revert hw
    refine Fin.lastCases ?_ (fun g' => ?_) g
    · intro hw
      rw [Program.lines_gate_last] at hw
      rw [show (line.mapWires Wire.Renaming.castSucc).wires k = Wire.castSucc (line.wires k) from rfl] at hw
      cases hwk : line.wires k with
      | input j => rw [hwk] at hw; cases hw
      | gate h' => rw [hwk] at hw; simp only [Wire.castSucc_gate, Wire.gate.injEq] at hw; subst hw; exact Fin.isLt h'
    · intro hw
      rw [Program.lines_gate_castSucc] at hw
      rw [show ((q.lines g').mapWires Wire.Renaming.castSucc).wires k
            = Wire.castSucc ((q.lines g').wires k) from rfl] at hw
      cases hwk : (q.lines g').wires k with
      | input j => rw [hwk] at hw; cases hw
      | gate h'' => rw [hwk] at hw; simp only [Wire.castSucc_gate, Wire.gate.injEq] at hw; subst hw
                    have := ih g' k h'' hwk; simp only [Fin.val_castSucc]; exact this

/-- Wire "rank" for the well-founded recursion defining `oleaves`. -/
def wIdx {gc : ℕ} : Wire n gc → ℕ | .input _ => 0 | .gate g => g.val + 1

theorem wIdx_arg_lt {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (k : Fin (signature.Arity (p.lines g).op)) :
    wIdx ((p.lines g).wires k) < wIdx (Wire.gate (inputCount := n) g) := by
  cases hwk : (p.lines g).wires k with
  | input j => show wIdx (Wire.input j) < wIdx (Wire.gate (inputCount := n) g); simp [wIdx]
  | gate h => have hlt := lines_gate_lt p g k h hwk
              show wIdx (Wire.gate (inputCount := n) h) < wIdx (Wire.gate (inputCount := n) g)
              simp only [wIdx]; omega
theorem wIdx_arg0_lt {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc) :
    wIdx (arg0 p g) < wIdx (Wire.gate (inputCount := n) g) := wIdx_arg_lt p g _
theorem wIdx_arg1_lt {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc) :
    wIdx (arg1 p g) < wIdx (Wire.gate (inputCount := n) g) := wIdx_arg_lt p g _

/-- The OR-leaves reachable from a wire: inputs yield `Sum.inl j`; `∨`-gates split; every
`∧`-gate is a leaf `Sum.inr g`. -/
noncomputable def oleaves {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Wire n gc → Finset (Fin n ⊕ Fin gc)
  | .input j => {Sum.inl j}
  | .gate g =>
    if isOrG (p.lines g).op then oleaves p (arg0 p g) ∪ oleaves p (arg1 p g)
    else {Sum.inr g}
termination_by w => wIdx w
decreasing_by
  · exact wIdx_arg0_lt p g
  · exact wIdx_arg1_lt p g

@[simp] theorem oleaves_input {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n) :
    oleaves p (Wire.input j) = {Sum.inl j} := by rw [oleaves]
theorem oleaves_gate {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc) :
    oleaves p (Wire.gate g) =
      if isOrG (p.lines g).op then oleaves p (arg0 p g) ∪ oleaves p (arg1 p g)
      else {Sum.inr g} := by rw [oleaves]

theorem oleaves_gate_or {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (h : (p.lines g).op = GateOp.or) :
    oleaves p (Wire.gate g) = oleaves p (arg0 p g) ∪ oleaves p (arg1 p g) := by
  rw [oleaves_gate, if_pos (by rw [h]; rfl)]

theorem oleaves_gate_and {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (h : (p.lines g).op = GateOp.and) :
    oleaves p (Wire.gate g) = {Sum.inr g} := by
  rw [oleaves_gate, if_neg (by rw [h]; simp [isOrG])]

/-- The variables among the OR-leaves: the extracted matrix row of a wire. -/
noncomputable def ovars {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Wire n gc → Finset (Fin n)
  | .input j => {j}
  | .gate g =>
    if isOrG (p.lines g).op then ovars p (arg0 p g) ∪ ovars p (arg1 p g)
    else ∅
termination_by w => wIdx w
decreasing_by
  · exact wIdx_arg0_lt p g
  · exact wIdx_arg1_lt p g

@[simp] theorem ovars_input {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n) :
    ovars p (Wire.input j) = {j} := by rw [ovars]

theorem ovars_gate {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc) :
    ovars p (Wire.gate g) =
      if isOrG (p.lines g).op then ovars p (arg0 p g) ∪ ovars p (arg1 p g) else ∅ := by
  rw [ovars]

theorem ovars_gate_or {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (h : (p.lines g).op = GateOp.or) :
    ovars p (Wire.gate g) = ovars p (arg0 p g) ∪ ovars p (arg1 p g) := by
  rw [ovars_gate, if_pos (by rw [h]; rfl)]

theorem ovars_gate_and {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (h : (p.lines g).op = GateOp.and) : ovars p (Wire.gate g) = ∅ := by
  rw [ovars_gate, if_neg (by rw [h]; simp [isOrG])]

/-- The function computed by a leaf. -/
noncomputable def leafFun {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    (Fin n ⊕ Fin gc) → (Fin n → Bool) → Bool
  | Sum.inl j => fun x => x j
  | Sum.inr k => fun x => pval p (Wire.gate k) x

/-- **Expansion.**  The value of a wire is the disjunction of its OR-leaf values. -/
theorem expand {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc) (x : Fin n → Bool),
      pval p w x = true ↔ ∃ L ∈ oleaves p w, leafFun p L x = true := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro x
    cases w with
    | input j =>
      simp only [pval_input, oleaves_input, Finset.mem_singleton]
      exact ⟨fun h => ⟨Sum.inl j, rfl, h⟩, fun ⟨L, hL, hx⟩ => by subst hL; exact hx⟩
    | gate g =>
      rw [oleaves_gate]
      by_cases hor : isOrG (p.lines g).op = true
      · rw [if_pos hor, pval_gate_or p g ((isOrG_iff _).mp hor) x, Bool.or_eq_true_iff]
        constructor
        · rintro (h | h)
          · obtain ⟨L, hL, hx⟩ := (ih (arg0 p g) (wIdx_arg0_lt p g) x).mp h
            exact ⟨L, Finset.mem_union_left _ hL, hx⟩
          · obtain ⟨L, hL, hx⟩ := (ih (arg1 p g) (wIdx_arg1_lt p g) x).mp h
            exact ⟨L, Finset.mem_union_right _ hL, hx⟩
        · rintro ⟨L, hL, hx⟩
          rcases Finset.mem_union.mp hL with hL | hL
          · exact Or.inl ((ih (arg0 p g) (wIdx_arg0_lt p g) x).mpr ⟨L, hL, hx⟩)
          · exact Or.inr ((ih (arg1 p g) (wIdx_arg1_lt p g) x).mpr ⟨L, hL, hx⟩)
      · rw [if_neg hor, pval_gate_and p g (isOrG_false _ hor) x, Bool.and_eq_true]
        constructor
        · intro hb
          refine ⟨Sum.inr g, Finset.mem_singleton_self _, ?_⟩
          show pval p (Wire.gate g) x = true
          rw [pval_gate_and p g (isOrG_false _ hor) x, Bool.and_eq_true]; exact ⟨hb.1, hb.2⟩
        · rintro ⟨L, hL, hx⟩
          rw [Finset.mem_singleton] at hL; subst hL
          have : pval p (Wire.gate g) x = true := hx
          rw [pval_gate_and p g (isOrG_false _ hor) x, Bool.and_eq_true] at this; exact this

/-- A wire with nonempty `ovars` is an input or an `∨`-gate output. -/
def orWire {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (w : Wire n gc) : Prop :=
  (∃ j, w = Wire.input j) ∨ (∃ g, w = Wire.gate g ∧ isOrG (p.lines g).op = true)

theorem orWire_of_ovars {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc), ovars p w ≠ ∅ → orWire p w := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro hw
    cases w with
    | input j => exact Or.inl ⟨j, rfl⟩
    | gate g =>
      rw [ovars_gate] at hw
      by_cases hor : isOrG (p.lines g).op = true
      · exact Or.inr ⟨g, rfl, hor⟩
      · rw [if_neg hor] at hw; exact absurd rfl hw

/-- **Propagation into an OR wire.**  If `w` is an input or `∨`-gate output with nonempty
`ovars`, then setting all its `ovars` true makes `w` true. -/
theorem pval_of_ovars {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc), orWire p w → ovars p w ≠ ∅ →
    ∀ x : Fin n → Bool, (∀ j ∈ ovars p w, x j = true) → pval p w x = true := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro hw hne x hx
    cases w with
    | input j =>
      show x j = true
      exact hx j (by rw [ovars_input]; exact Finset.mem_singleton_self j)
    | gate g =>
      have hg2 : ∃ g', Wire.gate (inputCount := n) g = Wire.gate (inputCount := n) g' ∧ isOrG (p.lines g').op = true := by
        rcases hw with ⟨j, hj⟩ | h
        · exact (nomatch hj)
        · exact h
      obtain ⟨g', hgg, hg'⟩ := hg2
      have hgg' : g' = g := by simpa using hgg.symm
      cases hgg'
      have hor : (p.lines g).op = GateOp.or := (isOrG_iff _).mp hg'
      rw [pval_gate_or p g hor]
      rw [Bool.or_eq_true_iff]
      have hx' : ∀ j, j ∈ ovars p (arg0 p g) ∪ ovars p (arg1 p g) → x j = true := by
        intro j hj; exact hx j (by rw [ovars_gate_or p g hor]; exact hj)
      by_cases h0 : ovars p (arg0 p g) = ∅
      · right
        have h1 : ovars p (arg1 p g) ≠ ∅ := by
          intro h1; apply hne; rw [ovars_gate_or p g hor, h0, h1, Finset.union_empty]
        have hx1 : ∀ j ∈ ovars p (arg1 p g), x j = true :=
          fun j hj => hx' j (Finset.mem_union_right _ hj)
        exact ih (arg1 p g) (wIdx_arg1_lt p g) (orWire_of_ovars p _ h1) h1 x hx1
      · left
        have hx0 : ∀ j ∈ ovars p (arg0 p g), x j = true :=
          fun j hj => hx' j (Finset.mem_union_left _ hj)
        exact ih (arg0 p g) (wIdx_arg0_lt p g) (orWire_of_ovars p _ h0) h0 x hx0

/-- Membership in `ovars` corresponds to a variable OR-leaf. -/
theorem mem_ovars {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (w : Wire n gc) (j : Fin n) :
    j ∈ ovars p w ↔ Sum.inl j ∈ oleaves p w := by
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    cases w with
    | input k =>
      rw [ovars_input, oleaves_input, Finset.mem_singleton, Finset.mem_singleton]
      exact Iff.of_eq (Sum.inl.injEq j k).symm
    | gate g =>
      rw [ovars_gate, oleaves_gate]
      by_cases hor : isOrG (p.lines g).op = true
      · rw [if_pos hor, if_pos hor]
        rw [Finset.mem_union, Finset.mem_union]
        rw [ih (arg0 p g) (wIdx_arg0_lt p g), ih (arg1 p g) (wIdx_arg1_lt p g)]
      · rw [if_neg hor, if_neg hor]; simp

/-- An AND-gate leaf of `oleaves p w` sits at a strictly smaller gate index than the rank of `w`. -/
theorem oleaves_inr_lt {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc) (m : Fin gc), Sum.inr m ∈ oleaves p w → m.val < wIdx w := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro m hm
    cases w with
    | input j => rw [oleaves_input] at hm; simp at hm
    | gate g =>
      rw [oleaves_gate] at hm
      by_cases hor : isOrG (p.lines g).op = true
      · rw [if_pos hor] at hm
        rcases Finset.mem_union.mp hm with hm | hm
        · have hlt := ih (arg0 p g) (wIdx_arg0_lt p g) m hm
          have h2 := wIdx_arg0_lt p g
          simp only [wIdx] at hlt h2 ⊢; omega
        · have hlt := ih (arg1 p g) (wIdx_arg1_lt p g) m hm
          have h2 := wIdx_arg1_lt p g
          simp only [wIdx] at hlt h2 ⊢; omega
      · rw [if_neg hor, Finset.mem_singleton] at hm
        have : m = g := by simpa using hm
        subst this; simp only [wIdx]; omega

/-- The indicator of a single coordinate. -/
def one (j : Fin n) : Fin n → Bool := fun t => decide (t = j)
/-- The indicator of a pair of coordinates. -/
def two (j j' : Fin n) : Fin n → Bool := fun t => decide (t = j) || decide (t = j')

@[simp] theorem one_same (j : Fin n) : one j j = true := by simp [one]
theorem one_of_ne {j t : Fin n} (h : t ≠ j) : one j t = false := by simp [one, h]
@[simp] theorem two_left (j j' : Fin n) : two j j' j = true := by simp [two]
@[simp] theorem two_right (j j' : Fin n) : two j j' j' = true := by simp [two]
theorem two_eq_true {j j' t : Fin n} (h : two j j' t = true) : t = j ∨ t = j' := by
  simp only [two, Bool.or_eq_true, decide_eq_true_eq] at h; exact h

/-- If `j ∈ ovars p w` and `x j = true`, then `pval p w x = true` for any OR wire `w`. -/
theorem pval_true_of_mem {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (w : Wire n gc)
    (j : Fin n) (x : Fin n → Bool) (hj : j ∈ ovars p w) (hx : x j = true) : pval p w x = true := by
  rw [expand]
  exact ⟨Sum.inl j, (mem_ovars p w j).mp hj, hx⟩

/-- A leaf `Sum.inr m` of the OR-leaves of an `∨`-gate output `g` has `m.val < g.val`. -/
theorem oleaves_inr_gate_lt {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (g : Fin gc) (m : Fin gc) (hor : isOrG (p.lines g).op = true)
    (hm : Sum.inr m ∈ oleaves p (Wire.gate g)) : m.val < g.val := by
  rw [oleaves_gate_or p g ((isOrG_iff _).mp hor)] at hm
  rcases Finset.mem_union.mp hm with hm | hm
  · have := oleaves_inr_lt p (arg0 p g) m hm
    have := wIdx_arg0_lt p g; simp only [wIdx] at this; simp only [wIdx] at *; omega
  · have := oleaves_inr_lt p (arg1 p g) m hm
    have := wIdx_arg1_lt p g; simp only [wIdx] at this; simp only [wIdx] at *; omega

/-- `wgIdx` of an argument wire is at most the gate's index. -/
theorem wIdx_arg0_le {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (m : Fin gc) :
    wIdx (arg0 p m) ≤ m.val := by
  cases hwk : arg0 p m with
  | input j => simp [wIdx]
  | gate g =>
    have : g.val < m.val := by
      apply lines_gate_lt p m
      · -- arg0 p m = (p.lines m).wires (cast ...0) = gate g
        exact hwk
    simp only [wIdx]; omega
theorem wIdx_arg1_le {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (m : Fin gc) :
    wIdx (arg1 p m) ≤ m.val := by
  cases hwk : arg1 p m with
  | input j => simp [wIdx]
  | gate g =>
    have : g.val < m.val := lines_gate_lt p m _ g hwk
    simp only [wIdx]; omega

/-- A gate leaf `Sum.inr m` of `oleaves p w` is an AND-gate. -/
theorem oleaves_inr_is_and {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc) (m : Fin gc), Sum.inr m ∈ oleaves p w → (p.lines m).op = GateOp.and := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro m hm
    cases w with
    | input j => rw [oleaves_input] at hm; simp at hm
    | gate g =>
      rw [oleaves_gate] at hm
      by_cases hor : isOrG (p.lines g).op = true
      · rw [if_pos hor] at hm
        rcases Finset.mem_union.mp hm with hm | hm
        · exact ih (arg0 p g) (wIdx_arg0_lt p g) m hm
        · exact ih (arg1 p g) (wIdx_arg1_lt p g) m hm
      · rw [if_neg hor, Finset.mem_singleton] at hm
        have : m = g := by simpa using hm
        subst this; exact isOrG_false _ hor

/-- **Arg lemma.**  For an OR wire `w` that is shift-closed (`j ∈ ovars w → j' ∈ ovars w`) and
whose AND-gate leaves are handled (`hsmall`), truth at `{j, j'}` implies truth at `{j'}`. -/
theorem arg_shift {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j j' : Fin n) :
    ∀ (w : Wire n gc), (j ∈ ovars p w → j' ∈ ovars p w) →
    (∀ (m : Fin gc), m.val < wIdx w → (p.lines m).op = GateOp.and →
       pval p (Wire.gate m) (bIndicator ({j, j'} : Finset (Fin n))) = true →
       pval p (Wire.gate m) (bIndicator ({j'} : Finset (Fin n))) = true) →
    pval p w (bIndicator ({j, j'} : Finset (Fin n))) = true →
    pval p w (bIndicator ({j'} : Finset (Fin n))) = true := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro hgood hsmall hp
    rw [expand] at hp ⊢
    obtain ⟨L, hL, hval⟩ := hp
    rcases L with t | m
    · have ht : bIndicator ({j, j'} : Finset (Fin n)) t = true := hval
      rw [bIndicator_apply, decide_eq_true_eq] at ht
      rcases Finset.mem_insert.mp ht with htj | ht
      · -- t = j
        have hjmem : Sum.inl j ∈ oleaves p w := by rw [← htj]; exact hL
        have hjv : j ∈ ovars p w := (mem_ovars p w j).mpr hjmem
        have hj'v : j' ∈ ovars p w := hgood hjv
        exact ⟨Sum.inl j', (mem_ovars p w j').mp hj'v, by
          simp only [leafFun, bIndicator_apply, Finset.mem_singleton, decide_true]⟩
      · -- t = j'
        rw [Finset.mem_singleton] at ht
        have hj'mem : Sum.inl j' ∈ oleaves p w := by rw [← ht]; exact hL
        exact ⟨Sum.inl j', hj'mem, by
          simp only [leafFun, bIndicator_apply, Finset.mem_singleton, decide_true]⟩
    · have hlt : m.val < wIdx w := oleaves_inr_lt p w m hL
      have hand : (p.lines m).op = GateOp.and := oleaves_inr_is_and p w m hL
      exact ⟨Sum.inr m, hL, hsmall m hlt hand hval⟩

/-- **AND-gate shift.**  Under column dominance `hdom`, `u_m({j,j'}) = 1 → u_m({j'}) = 1`. -/
theorem and_shift {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j j' : Fin n)
    (hdom : ∀ (m : Fin gc) (a : Wire n gc), (a = arg0 p m ∨ a = arg1 p m) →
      (p.lines m).op = GateOp.and → j ∈ ovars p a → j' ∈ ovars p a) :
    ∀ (m : Fin gc), (p.lines m).op = GateOp.and →
      pval p (Wire.gate m) (bIndicator ({j, j'} : Finset (Fin n))) = true →
      pval p (Wire.gate m) (bIndicator ({j'} : Finset (Fin n))) = true := by
  intro m
  induction m using (measure (fun m : Fin gc => m.val)).wf.induction with
  | _ m ih =>
    intro hand hp
    rw [pval_gate_and p m hand] at hp ⊢
    rw [Bool.and_eq_true] at hp ⊢
    refine ⟨?_, ?_⟩
    · apply arg_shift p j j' (arg0 p m) (hdom m (arg0 p m) (Or.inl rfl) hand)
      · intro m' hm' hand' hp'
        exact ih m' (show m'.val < m.val from by have h1 := wIdx_arg0_le p m; omega) hand' hp'
      · exact hp.1
    · apply arg_shift p j j' (arg1 p m) (hdom m (arg1 p m) (Or.inr rfl) hand)
      · intro m' hm' hand' hp'
        exact ih m' (show m'.val < m.val from by have h1 := wIdx_arg1_le p m; omega) hand' hp'
      · exact hp.2

/-- `one j` has weight `1`; hence `T_n^2` is false there (for `2 ≤ n`). -/
theorem threshold_two_one (hn : 2 ≤ n) (j : Fin n) :
    threshold n 2 (bIndicator ({j} : Finset (Fin n))) = false := by
  have hcard : weight (bIndicator ({j} : Finset (Fin n))) = 1 := by
    unfold weight
    have h : (Finset.univ.filter (fun i => bIndicator ({j} : Finset (Fin n)) i = true)) = {j} := by
      ext i; simp [bIndicator_apply]
    rw [h]; simp
  unfold threshold
  rw [hcard]
  simp

theorem threshold_two_two (j j' : Fin n) (hjj : j ≠ j') :
    threshold n 2 (bIndicator ({j, j'} : Finset (Fin n))) = true := by
  have hcard : weight (bIndicator ({j, j'} : Finset (Fin n))) = 2 := by
    unfold weight
    have h : (Finset.univ.filter (fun i => bIndicator ({j, j'} : Finset (Fin n)) i = true)) = {j, j'} := by
      ext i; simp [bIndicator_apply]
    rw [h, Finset.card_pair hjj]
  unfold threshold
  rw [hcard]
  simp

/-- **Incomparability.**  For a circuit computing `T_n^2` (`n ≥ 2`) at output wire `o`, if for every
`∧`-gate argument the OR-sum contains `j'` whenever it contains `j` (`hdom`), then `j = j'`.
Equivalently, the extracted matrix columns are pairwise incomparable. -/
theorem cols_incomparable {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    (j j' : Fin n)
    (hdom : ∀ (m : Fin gc) (a : Wire n gc), (a = arg0 p m ∨ a = arg1 p m) →
      (p.lines m).op = GateOp.and → j ∈ ovars p a → j' ∈ ovars p a) : j = j' := by
  by_contra hjj
  have h2 : pval p o (bIndicator ({j, j'} : Finset (Fin n))) = true := by
    rw [hcomp, threshold_two_two j j' hjj]
  rw [expand] at h2
  obtain ⟨L, hL, hval⟩ := h2
  rcases L with t | m
  · -- variable leaf: `t ∈ {j, j'}`, so output true at a weight-1 input
    have ht : bIndicator ({j, j'} : Finset (Fin n)) t = true := hval
    rw [bIndicator_apply, decide_eq_true_eq] at ht
    rcases Finset.mem_insert.mp ht with htj | ht
    · -- t = j
      have hjv : j ∈ ovars p o := (mem_ovars p o j).mpr (by rw [← htj]; exact hL)
      have : pval p o (bIndicator ({j} : Finset (Fin n))) = true :=
        pval_true_of_mem p o j _ hjv (by simp)
      rw [hcomp, threshold_two_one hn j] at this; exact absurd this (by simp)
    · -- t = j'
      rw [Finset.mem_singleton] at ht
      have hjv : j' ∈ ovars p o := (mem_ovars p o j').mpr (by rw [← ht]; exact hL)
      have : pval p o (bIndicator ({j'} : Finset (Fin n))) = true :=
        pval_true_of_mem p o j' _ hjv (by simp)
      rw [hcomp, threshold_two_one hn j'] at this; exact absurd this (by simp)
  · -- AND-gate leaf: `u_m({j,j'}) = 1`, shift to `u_m({j'}) = 1`, hence output true at weight 1
    have hand : (p.lines m).op = GateOp.and := oleaves_inr_is_and p o m hL
    have hu : pval p (Wire.gate m) (bIndicator ({j, j'} : Finset (Fin n))) = true := hval
    have hu' : pval p (Wire.gate m) (bIndicator ({j'} : Finset (Fin n))) = true :=
      and_shift p j j' hdom m hand hu
    have : pval p o (bIndicator ({j'} : Finset (Fin n))) = true :=
      (expand p o _).mpr ⟨Sum.inr m, hL, hu'⟩
    rw [hcomp, threshold_two_one hn j'] at this; exact absurd this (by simp)

/-- The nonempty `∧`-gate argument wires: the rows of the extracted matrix. -/
noncomputable def Arows {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Finset (Wire n gc) := by
  classical
  exact ((Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and)).biUnion
    (fun m => ({arg0 p m, arg1 p m} : Finset (Wire n gc)))).filter (fun w => ovars p w ≠ ∅)

theorem Arows_card_le {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    (Arows p).card ≤ 2 * gc := by
  classical
  have h1 : (Arows p).card ≤
      ((Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and)).biUnion
        (fun m => ({arg0 p m, arg1 p m} : Finset (Wire n gc)))).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have h2 : ((Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and)).biUnion
        (fun m => ({arg0 p m, arg1 p m} : Finset (Wire n gc)))).card ≤
      ∑ m ∈ Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and),
        ({arg0 p m, arg1 p m} : Finset (Wire n gc)).card := Finset.card_biUnion_le
  have h3 : ∑ m ∈ Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and),
        ({arg0 p m, arg1 p m} : Finset (Wire n gc)).card ≤
      ∑ _m ∈ Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and), 2 := by
    apply Finset.sum_le_sum; intro m _; exact Finset.card_le_two
  have h4 : ∑ _m ∈ Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and), 2 =
      2 * (Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and)).card := by
    rw [Finset.sum_const, smul_eq_mul]; ring
  have h5 : (Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and)).card ≤ gc := by
    have := Finset.card_filter_le Finset.univ (fun m : Fin gc => (p.lines m).op = GateOp.and)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  omega

noncomputable def rowEquiv {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Fin (Arows p).card ≃ ↥(Arows p) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm

noncomputable def rowWire {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (i : Fin (Arows p).card) : Wire n gc := (rowEquiv p i).1

theorem rowWire_mem {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (i : Fin (Arows p).card) : rowWire p i ∈ Arows p := (rowEquiv p i).2

/-- The extracted matrix: rows are the nonempty `∧`-gate argument wires, columns the variables. -/
noncomputable def Amat {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Lin.BMat (Arows p).card n :=
  fun i j => decide (j ∈ ovars p (rowWire p i))

@[simp] theorem Amat_apply {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (i : Fin (Arows p).card) (j : Fin n) : Amat p i j = decide (j ∈ ovars p (rowWire p i)) := rfl

theorem Amat_no_zero_row {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (i : Fin (Arows p).card) : ∃ j, Amat p i j = true := by
  have hmem := rowWire_mem p i
  simp only [Arows, Finset.mem_filter] at hmem
  obtain ⟨_, hne⟩ := hmem
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  refine ⟨j, ?_⟩
  rw [Amat_apply, decide_eq_true_eq]; exact hj

/-- Every nonempty AND-argument wire is some row of `Amat`. -/
theorem dec_imp (a b : Prop) [Decidable a] [Decidable b] (h : decide a ≤ decide b) (ha : a) : b := by
  cases hb : decide b with
  | false => rw [hb, decide_eq_true ha] at h; exact absurd h (by decide)
  | true => exact of_decide_eq_true hb

theorem mem_Arows_iff {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (a : Wire n gc) :
    a ∈ Arows p ↔ (∃ m : Fin gc, (a = arg0 p m ∨ a = arg1 p m) ∧
      (p.lines m).op = GateOp.and) ∧ ovars p a ≠ ∅ := by
  classical
  unfold Arows
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨m, hm, ham⟩, hne⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    refine ⟨⟨m, ?_, hm⟩, hne⟩
    rcases Finset.mem_insert.mp ham with h | h
    · exact Or.inl h
    · rw [Finset.mem_singleton] at h; exact Or.inr h
  · rintro ⟨⟨m, ham, hand⟩, hne⟩
    refine ⟨⟨m, ?_, ?_⟩, hne⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hand
    · rcases ham with h | h
      · rw [h]; exact Finset.mem_insert_self _ _
      · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem Amat_cols_incomparable {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) :
    Lin.RowsIncomparable (fun j (i : Fin (Arows p).card) => Amat p i j) := by
  intro j j' hjj hle
  exact hjj (cols_incomparable p o hn hcomp j j' (by
    intro m a ham hand hja
    have hane : ovars p a ≠ ∅ := Finset.ne_empty_of_mem hja
    have hamem : a ∈ Arows p := (mem_Arows_iff p a).mpr ⟨⟨m, ham, hand⟩, hane⟩
    obtain ⟨i, hi⟩ := (rowEquiv p).surjective ⟨a, hamem⟩
    have hrow : rowWire p i = a := by simp only [rowWire, hi]
    have hb : (fun i => Amat p i j) i ≤ (fun i => Amat p i j') i := hle i
    simp only [Amat_apply, hrow] at hb
    exact dec_imp _ _ hb hja))

/-- **Independence.**  If no `∧`-gate argument has `j` in its OR-sum, then any OR-wire `w`
with `j ∉ ovars p w` has a value independent of `x j`.  (Strong induction on `wIdx`.) -/
theorem indep {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n)
    (hHj : ∀ (m : Fin gc) (a : Wire n gc), (a = arg0 p m ∨ a = arg1 p m) →
      (p.lines m).op = GateOp.and → j ∉ ovars p a) :
    ∀ (w : Wire n gc), j ∉ ovars p w → ∀ x : Fin n → Bool, ∀ b : Bool,
      pval p w x = pval p w (Function.update x j b) := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro hwj x b
    cases w with
    | input t =>
      show x t = Function.update x j b t
      rw [ovars_input] at hwj
      have htj : t ≠ j := by rintro rfl; exact hwj (Finset.mem_singleton_self t)
      simp [htj]
    | gate g =>
      by_cases hor : isOrG (p.lines g).op = true
      · have hop : (p.lines g).op = GateOp.or := (isOrG_iff _).mp hor
        rw [pval_gate_or p g hop, pval_gate_or p g hop]
        rw [ovars_gate_or p g hop] at hwj
        have h0 : j ∉ ovars p (arg0 p g) := fun h => hwj (Finset.mem_union_left _ h)
        have h1 : j ∉ ovars p (arg1 p g) := fun h => hwj (Finset.mem_union_right _ h)
        rw [ih (arg0 p g) (wIdx_arg0_lt p g) h0 x b,
            ih (arg1 p g) (wIdx_arg1_lt p g) h1 x b]
      · have hand : (p.lines g).op = GateOp.and := isOrG_false _ hor
        rw [pval_gate_and p g hand, pval_gate_and p g hand]
        have h0 : j ∉ ovars p (arg0 p g) := hHj g (arg0 p g) (Or.inl rfl) hand
        have h1 : j ∉ ovars p (arg1 p g) := hHj g (arg1 p g) (Or.inr rfl) hand
        rw [ih (arg0 p g) (wIdx_arg0_lt p g) h0 x b,
            ih (arg1 p g) (wIdx_arg1_lt p g) h1 x b]

/-- If some AND-gate argument `a` on side `s` contains `j`, then column `j` of `Amat` is nonzero. -/
theorem Amat_col_of_mem {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n)
    (m : Fin gc) (a : Wire n gc) (ham : a = arg0 p m ∨ a = arg1 p m)
    (hand : (p.lines m).op = GateOp.and) (hja : j ∈ ovars p a) :
    ∃ i : Fin (Arows p).card, Amat p i j = true := by
  have hane : ovars p a ≠ ∅ := Finset.ne_empty_of_mem hja
  have hamem : a ∈ Arows p := (mem_Arows_iff p a).mpr ⟨⟨m, ham, hand⟩, hane⟩
  obtain ⟨i, hi⟩ := (rowEquiv p).surjective ⟨a, hamem⟩
  refine ⟨i, ?_⟩
  rw [Amat_apply]
  rw [show rowWire p i = a from by simp only [rowWire, hi]]
  exact decide_eq_true hja

/-- **No zero column.**  For a circuit computing `T_n^2` (`n ≥ 2`), every variable `j` appears in
some extracted row (column `j` of `Amat` is nonzero). -/
theorem Amat_no_zero_col {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    (j : Fin n) : ∃ i : Fin (Arows p).card, Amat p i j = true := by
  by_contra hcon
  push Not at hcon
  have hcolfalse : ∀ (i : Fin (Arows p).card), Amat p i j = false := fun i => by
    rw [← Bool.not_eq_true]; exact hcon i
  have hHj : ∀ (m : Fin gc) (a : Wire n gc), (a = arg0 p m ∨ a = arg1 p m) →
      (p.lines m).op = GateOp.and → j ∉ ovars p a := by
    intro m a ham hand hja
    obtain ⟨i, hi⟩ := Amat_col_of_mem p j m a ham hand hja
    rw [hcolfalse i] at hi; exact absurd hi (by simp)
  have hjo : j ∉ ovars p o := by
    intro hjo
    have : pval p o (bIndicator ({j} : Finset (Fin n))) = true :=
      pval_true_of_mem p o j _ hjo (by simp [bIndicator_apply])
    rw [hcomp, threshold_two_one hn j] at this; exact absurd this (by simp)
  have ind := indep p j hHj o hjo
  -- pick j' ≠ j (exists since n ≥ 2)
  obtain ⟨j', hj'⟩ : ∃ j' : Fin n, j' ≠ j := by
    by_contra h; push Not at h
    have hc : ∀ a : Fin n, a = j := h
    have : (Finset.univ : Finset (Fin n)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb; rw [hc a, hc b]
    rw [Finset.card_univ, Fintype.card_fin] at this; omega
  -- test at {j, j'}: T_2 = true, but output is independent of x j, hence equals value at {j'}
  set x2 : Fin n → Bool := bIndicator ({j, j'} : Finset (Fin n)) with hx2
  have hTrue : pval p o x2 = threshold n 2 x2 := hcomp x2
  rw [threshold_two_two j j' (Ne.symm hj')] at hTrue
  -- x2 = update (bIndicator {j'}) j true
  have hx2eq : x2 = Function.update (bIndicator ({j'} : Finset (Fin n))) j true := by
    funext t
    rw [hx2]
    by_cases htj : t = j
    · subst htj
      simp [bIndicator_apply, Function.update]
    · rw [show Function.update (bIndicator ({j'} : Finset (Fin n))) j true t
            = bIndicator ({j'} : Finset (Fin n)) t from by simp [htj]]
      simp only [bIndicator_apply]
      rw [decide_eq_decide]
      constructor
      · intro hh
        rcases Finset.mem_insert.mp hh with h | h
        · exact absurd h htj
        · exact h
      · intro h; exact Finset.mem_insert_of_mem h
  have hind : pval p o (bIndicator ({j'} : Finset (Fin n)))
      = pval p o (Function.update (bIndicator ({j'} : Finset (Fin n))) j true) :=
    ind (bIndicator ({j'} : Finset (Fin n))) true
  rw [← hx2eq] at hind
  rw [← hind] at hTrue
  -- now hTrue : pval o (bIndicator {j'}) = true, contradicting threshold at weight 1
  rw [hcomp, threshold_two_one hn j'] at hTrue; exact absurd hTrue (by simp)

noncomputable def orGates {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Finset (Fin gc) := by
  classical
  exact (Finset.univ.filter (fun m => (p.lines m).op = GateOp.or)).filter
    (fun m => ovars p (Wire.gate m) ≠ ∅)

section Box
variable {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)

noncomputable def ogIso : Fin (orGates p).card ≃o ↥(orGates p) := (orGates p).orderIsoOfFin rfl
noncomputable def ogGate (i : Fin (orGates p).card) : Fin gc := (ogIso p i).1
theorem ogGate_mem (i : Fin (orGates p).card) : ogGate p i ∈ orGates p := (ogIso p i).2
theorem ogGate_or (i : Fin (orGates p).card) : (p.lines (ogGate p i)).op = GateOp.or := by
  have := ogGate_mem p i
  simp only [orGates, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this.1
noncomputable def ogPos (h : Fin gc) (hm : h ∈ orGates p) : Fin (orGates p).card :=
  (ogIso p).symm ⟨h, hm⟩
theorem ogGate_ovars_ne (i : Fin (orGates p).card) : ovars p (Wire.gate (ogGate p i)) ≠ ∅ := by
  have := ogGate_mem p i
  simp only [orGates, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this.2

theorem ogGate_ogPos (h : Fin gc) (hm : h ∈ orGates p) : ogGate p (ogPos p h hm) = h := by
  unfold ogGate ogPos; exact congrArg Subtype.val ((ogIso p).apply_symm_apply ⟨h, hm⟩)
theorem ogPos_irrel (h : Fin gc) (hm1 hm2 : h ∈ orGates p) :
    ogPos p h hm1 = ogPos p h hm2 := by
  unfold ogPos; congr 1

theorem ogPos_lt {h h' : Fin gc} (hh : h ∈ orGates p) (hh' : h' ∈ orGates p) (hlt : h.val < h'.val) :
    (ogPos p h hh).val < (ogPos p h' hh').val := by
  have hfin : (⟨h, hh⟩ : ↥(orGates p)) < ⟨h', hh'⟩ := hlt
  have := (ogIso p).symm.lt_iff_lt.mpr hfin
  simpa [ogPos] using this

theorem mem_orGates_of_or {h : Fin gc} (hor : (p.lines h).op = GateOp.or)
    (hne : ovars p (Wire.gate h) ≠ ∅) : h ∈ orGates p := by
  simp only [orGates, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hor, hne⟩

/-- The vertex of a kept wire (`ovars ≠ ∅`). -/
noncomputable def wireVtx (w : Wire n gc) (hw : ovars p w ≠ ∅) : Fin (n + (orGates p).card) :=
  match w with
  | .input j => ⟨j.1, by omega⟩
  | .gate g =>
    have hmem : g ∈ orGates p := by
      rcases orWire_of_ovars p (Wire.gate g) hw with ⟨j, hj⟩ | ⟨g', hg', hor⟩
      · exact absurd hj (by simp)
      · have hgg : g' = g := by simpa using hg'.symm
        rw [hgg] at hor
        exact mem_orGates_of_or p ((isOrG_iff _).mp hor) hw
    ⟨n + (ogPos p g hmem).1, by have := (ogPos p g hmem).2; omega⟩

theorem wireVtx_input (j : Fin n) (hw : ovars p (Wire.input j) ≠ ∅) :
    wireVtx p (Wire.input j) hw = ⟨j.1, by omega⟩ := rfl

/-- Predecessor list of the `i`-th kept OR-gate. -/
noncomputable def Bpreds (i : Fin (orGates p).card) : List (Fin (n + (orGates p).card)) := by
  classical
  exact ([arg0 p (ogGate p i), arg1 p (ogGate p i)]).filterMap
    (fun w => if h : ovars p w ≠ ∅ then some (wireVtx p w h) else none)

theorem wireVtx_gate_val (g : Fin gc) (hne : ovars p (Wire.gate g) ≠ ∅) :
    ∃ hm : g ∈ orGates p, (wireVtx p (Wire.gate g) hne).1 = n + (ogPos p g hm).1 := by
  have hmem : g ∈ orGates p := by
    rcases orWire_of_ovars p (Wire.gate g) hne with ⟨j, hj⟩ | ⟨g', hg', hor⟩
    · exact absurd hj (by simp)
    · have hgg : g' = g := by simpa using hg'.symm
      rw [hgg] at hor
      exact mem_orGates_of_or p ((isOrG_iff _).mp hor) hne
  refine ⟨hmem, ?_⟩
  simp only [wireVtx]

theorem wireVtx_gate_lt (i : Fin (orGates p).card) (g : Fin gc)
    (hglt : g.val < (ogGate p i).val)
    (hne : ovars p (Wire.gate g) ≠ ∅) :
    (wireVtx p (Wire.gate g) hne).1 < n + i.1 := by
  obtain ⟨hm, hval⟩ := wireVtx_gate_val (p := p) g hne
  rw [hval]
  have hpos : (ogPos p g hm).val < i.val := by
    have h1 := ogPos_lt p hm (ogGate_mem p i) hglt
    have h2 : ogPos p (ogGate p i) (ogGate_mem p i) = i := by
      unfold ogPos ogGate
      exact (ogIso p).symm_apply_apply i
    rw [h2] at h1; exact h1
  omega

theorem arg0_vtx_lt (i : Fin (orGates p).card) (hne : ovars p (arg0 p (ogGate p i)) ≠ ∅) :
    (wireVtx p (arg0 p (ogGate p i)) hne).1 < n + i.1 := by
  generalize harg : arg0 p (ogGate p i) = w at hne ⊢
  cases w with
  | input j =>
    have : wireVtx p (Wire.input j) hne = ⟨j.1, by omega⟩ := rfl
    rw [this]; simp; omega
  | gate g =>
    have hglt := lines_gate_lt p (ogGate p i) _ g harg
    exact wireVtx_gate_lt p i g hglt hne

theorem arg1_vtx_lt (i : Fin (orGates p).card) (hne : ovars p (arg1 p (ogGate p i)) ≠ ∅) :
    (wireVtx p (arg1 p (ogGate p i)) hne).1 < n + i.1 := by
  generalize harg : arg1 p (ogGate p i) = w at hne ⊢
  cases w with
  | input j =>
    have : wireVtx p (Wire.input j) hne = ⟨j.1, by omega⟩ := rfl
    rw [this]; simp; omega
  | gate g =>
    have hglt := lines_gate_lt p (ogGate p i) _ g harg
    exact wireVtx_gate_lt p i g hglt hne

theorem Bpreds_acyclic (i : Fin (orGates p).card) {u : Fin (n + (orGates p).card)}
    (hu : u ∈ Bpreds p i) : u.1 < n + i.1 := by
  classical
  unfold Bpreds at hu
  rw [List.mem_filterMap] at hu
  obtain ⟨w, hw, huw⟩ := hu
  have hw' : w = arg0 p (ogGate p i) ∨ w = arg1 p (ogGate p i) := by simpa using hw
  split at huw
  · rename_i hne
    rw [Option.some.injEq] at huw
    rw [← huw]
    rcases hw' with h | h
    · subst h; exact arg0_vtx_lt p i hne
    · subst h; exact arg1_vtx_lt p i hne
  · exact absurd huw (by simp)

theorem Bpreds_reduced (i : Fin (orGates p).card) : 0 < (Bpreds p i).length := by
  classical
  have hne := ogGate_ovars_ne p i
  rw [ovars_gate_or p (ogGate p i) (ogGate_or p i)] at hne
  unfold Bpreds
  rw [List.length_pos_iff]
  intro hemp
  rw [List.filterMap_eq_nil_iff] at hemp
  by_cases ha : ovars p (arg0 p (ogGate p i)) = ∅
  · have hnon : ovars p (arg1 p (ogGate p i)) ≠ ∅ := by
      intro hc; exact hne (by rw [Finset.union_eq_empty]; exact ⟨ha, hc⟩)
    have := hemp (arg1 p (ogGate p i)) (by simp)
    rw [dif_pos hnon] at this; exact absurd this (by simp)
  · have := hemp (arg0 p (ogGate p i)) (by simp)
    rw [dif_pos ha] at this
    exact absurd this (by simp)


/-- The extracted `{∨}`-circuit: inputs are the `n` variables, non-input vertices are the kept
OR-gates, predecessors from `Bpreds`. -/
noncomputable def B : Lin.Circuit n where
  N := n + (orGates p).card
  hN := Nat.le_add_right n _
  preds := fun i => Bpreds p (Fin.cast (by omega) i)
  acyclic := fun i u hu => by
    have h := Bpreds_acyclic p (Fin.cast (by omega) i) hu
    simpa using h
  reduced := fun i => Bpreds_reduced p (Fin.cast (by omega) i)

theorem B_N : (B p).N = n + (orGates p).card := rfl
theorem B_N_sub : (B p).N - n = (orGates p).card := by rw [B_N]; omega

theorem B_idx (t : Fin (orGates p).card) :
    (B p).idx (Fin.cast (by rw [B_N]; omega) t) = ⟨n + t.1, by have := t.2; rw [B_N]; omega⟩ := by
  apply Fin.ext
  simp only [Lin.Circuit.idx, Fin.val_mk, Fin.val_cast]

theorem B_inputVertex (j : Fin n) : (B p).inputVertex j = ⟨j.1, by rw [B_N]; omega⟩ := by
  apply Fin.ext; rfl

/-- The predicate that a kept wire `w` maps to vertex number equal to its `wireVtx`. -/
theorem B_input_eq (j : Fin n) (h : ovars p (Wire.input j) ≠ ∅) :
    (B p).inputVertex j = wireVtx p (Wire.input j) h := by
  apply Fin.ext
  simp only [Lin.Circuit.inputVertex, wireVtx, B_N]

theorem B_idx_eq (t : Fin (orGates p).card) :
    (B p).idx (Fin.cast (by rw [B_N]; omega) t)
      = wireVtx p (Wire.gate (ogGate p t)) (ogGate_ovars_ne p t) := by
  apply Fin.ext
  rw [B_idx]
  have := wireVtx_gate_val (p := p) (ogGate p t) (ogGate_ovars_ne p t)
  obtain ⟨hm, hval⟩ := this
  rw [hval]
  simp only
  have h2 : ogPos p (ogGate p t) hm = t := by
    rw [ogPos_irrel (hm2 := ogGate_mem p t)]
    unfold ogPos ogGate
    exact (ogIso p).symm_apply_apply t
  rw [h2]

/-- Predecessor membership in `Bpreds t` corresponds to being `wireVtx` of a nonempty-`ovars` argument. -/
theorem mem_Bpreds {t : Fin (orGates p).card} {v : Fin (n + (orGates p).card)} :
    v ∈ Bpreds p t ↔ ∃ (w : Wire n gc) (hw : ovars p w ≠ ∅),
      (w = arg0 p (ogGate p t) ∨ w = arg1 p (ogGate p t)) ∧ wireVtx p w hw = v := by
  classical
  unfold Bpreds
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w, hw, hvw⟩
    have hw' : w = arg0 p (ogGate p t) ∨ w = arg1 p (ogGate p t) := by simpa using hw
    split at hvw
    · rename_i hne
      rw [Option.some.injEq] at hvw
      exact ⟨w, hne, hw', hvw⟩
    · exact absurd hvw (by simp)
  · rintro ⟨w, hw, harg, hwv⟩
    refine ⟨w, ?_, ?_⟩
    · simpa using harg
    · rw [← hwv]
      rw [dif_pos hw]

theorem wireVtx_irrel (w : Wire n gc) (h1 h2 : ovars p w ≠ ∅) :
    wireVtx p w h1 = wireVtx p w h2 := by
  cases w with
  | input j => rfl
  | gate g => unfold wireVtx; congr 1

theorem list_get_mem_transport {α} {l l' : List α} (h : l = l') {i : Fin l.length} {v : α}
    (hv : l.get i = v) : v ∈ l' := by
  subst h; rw [← hv]; exact List.get_mem _ i

theorem B_preds_cast (t : Fin (orGates p).card) :
    (B p).preds (Fin.cast (by rw [B_N]; omega) t) = Bpreds p t := by
  unfold B; simp only
  congr 1

theorem B_reach_idx (j : Fin n) (t : Fin (orGates p).card) :
    (B p).Reach ((B p).inputVertex j) ((B p).idx (Fin.cast (by rw [B_N]; omega) t))
    ↔ ∃ v ∈ Bpreds p t, (B p).Reach ((B p).inputVertex j) v := by
  constructor
  · intro hR
    have hb : ¬ ((B p).idx (Fin.cast (by rw [B_N]; omega) t)).1 < n := by
      rw [B_idx]; simp
    rcases Lin.Circuit.reach_cases_noninput _ hR hb with heq | ⟨t0, p0, hidx0, hrec⟩
    · exfalso
      have := congrArg Fin.val heq
      rw [Lin.Circuit.inputVertex, B_idx] at this
      simp only [Fin.val_mk] at this; omega
    · have ht0 : t0 = Fin.cast (by rw [B_N]; omega) t := (B p).idx_inj hidx0
      have hcast : (B p).preds t0 = Bpreds p t := by rw [ht0, B_preds_cast]
      exact ⟨(B p).preds t0 |>.get p0, hcast ▸ List.get_mem _ p0, hrec⟩
  · rintro ⟨v, hv, hrv⟩
    have hmem : v ∈ (B p).preds (Fin.cast (by rw [B_N]; omega) t) := by
      rw [B_preds_cast]; exact hv
    obtain ⟨i, hi⟩ := List.get_of_mem hmem
    exact hrv.trans ((B p).reach_step ⟨Fin.cast (by rw [B_N]; omega) t, i, hi, rfl⟩)

theorem Bpreds_wireVtx {t : Fin (orGates p).card} {v : Fin (n + (orGates p).card)}
    (hv : v ∈ Bpreds p t) :
    ∃ (a : Wire n gc) (h : ovars p a ≠ ∅),
      (a = arg0 p (ogGate p t) ∨ a = arg1 p (ogGate p t)) ∧ wireVtx p a h = v := by
  obtain ⟨w, hw, harg, hwv⟩ := (mem_Bpreds p).mp hv
  exact ⟨w, hw, harg, hwv⟩

theorem B_edge_idx (t : Fin (orGates p).card) (v : Fin (B p).N) :
    (B p).Edge v ((B p).idx (Fin.cast (by rw [B_N]; omega) t)) ↔ v ∈ Bpreds p t := by
  constructor
  · rintro ⟨t0, p0, hp0, hidx0⟩
    have ht0 : t0 = Fin.cast (by rw [B_N]; omega) t := (B p).idx_inj hidx0
    have hcast : (B p).preds t0 = Bpreds p t := by rw [ht0, B_preds_cast]
    exact hcast ▸ (hp0 ▸ List.get_mem _ p0)
  · intro hv
    have hmem : v ∈ (B p).preds (Fin.cast (by rw [B_N]; omega) t) := by
      rw [B_preds_cast]; exact hv
    obtain ⟨i, hi⟩ := List.get_of_mem hmem
    exact ⟨Fin.cast (by rw [B_N]; omega) t, i, hi, rfl⟩

/-- `B` edge from a vertex `v` to `wireVtx (gate g)` where `g = ogGate t`: iff `v ∈ Bpreds t`. -/
theorem B_edge_wireVtx (t : Fin (orGates p).card) (v : Fin (B p).N) :
    (B p).Edge v (wireVtx p (Wire.gate (ogGate p t)) (ogGate_ovars_ne p t))
      ↔ v ∈ Bpreds p t := by
  have hidx : (B p).idx (Fin.cast (by rw [B_N]; omega) t) = wireVtx p (Wire.gate (ogGate p t)) (ogGate_ovars_ne p t) := B_idx_eq p t
  rw [← hidx]
  exact B_edge_idx p t v

/-- **Reachability corresponds to `ovars`.** -/
theorem arg_wIdx_lt (g : Fin gc) (a : Wire n gc)
    (ha : a = arg0 p g ∨ a = arg1 p g) : wIdx a < wIdx (Wire.gate (inputCount := n) g) := by
  rcases ha with h | h
  · rw [h]; exact wIdx_arg0_lt p g
  · rw [h]; exact wIdx_arg1_lt p g

theorem wireVtx_eq_of_heq (p : Cslib.Circuits.Program signature n gc) {h1 h2 : Fin gc}
    (hh : h1 = h2) (p1 : ovars p (Wire.gate h1) ≠ ∅) (p2 : ovars p (Wire.gate h2) ≠ ∅) :
    wireVtx p (Wire.gate h2) p2 = wireVtx p (Wire.gate h1) p1 := by
  subst hh; exact wireVtx_irrel p _ _ _

theorem reach_wireVtx (j : Fin n) :
    ∀ (w : Wire n gc), (h : ovars p w ≠ ∅) →
      ((B p).Reach ((B p).inputVertex j) (wireVtx p w h) ↔ j ∈ ovars p w) := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro hne
    cases w with
    | input k =>
      rw [ovars_input] at ⊢
      rw [← B_input_eq p k hne]
      constructor
      · intro hR; rw [Lin.Circuit.reach_inputVertex] at hR; rw [hR]; exact Finset.mem_singleton_self k
      · intro hk; rw [Finset.mem_singleton] at hk; subst hk; exact Lin.Circuit.reach_refl _ _
    | gate g =>
      have hor : (p.lines g).op = GateOp.or := by
        rcases orWire_of_ovars p (Wire.gate g) hne with ⟨j', hj'⟩ | ⟨g', hg', hor'⟩
        · exact absurd hj' (by simp)
        · have hgg : g' = g := by simpa using hg'.symm
          rw [hgg] at hor'; exact (isOrG_iff _).mp hor'
      have hmem : g ∈ orGates p := mem_orGates_of_or p hor hne
      have hgt : ogGate p (ogPos p g hmem) = g := ogGate_ogPos p g hmem
      have hidx2 : (B p).idx (Fin.cast (by rw [B_N]; omega) (ogPos p g hmem))
          = wireVtx p (Wire.gate (ogGate p (ogPos p g hmem))) (ogGate_ovars_ne p (ogPos p g hmem)) :=
        B_idx_eq p (ogPos p g hmem)
      have hidxw : (B p).idx (Fin.cast (by rw [B_N]; omega) (ogPos p g hmem))
          = wireVtx p (Wire.gate g) hne := by
        rw [hidx2]
        exact (wireVtx_eq_of_heq p hgt (ogGate_ovars_ne p (ogPos p g hmem)) hne).symm
      rw [← hidxw, B_reach_idx, ovars_gate_or p g hor]
      constructor
      · rintro ⟨v, hv, hrv⟩
        obtain ⟨a, ha, harg, haeq⟩ := Bpreds_wireVtx p hv
        rw [← haeq] at hrv; rw [Finset.mem_union]
        have hlt : wIdx a < wIdx (Wire.gate (inputCount := n) g) := by
          rw [← ogGate_ogPos p g hmem]; exact arg_wIdx_lt p _ a harg
        rcases harg with harg | harg
        · left
          have := (ih a hlt ha).mp hrv
          rw [harg] at this
          rwa [ogGate_ogPos p g hmem] at this
        · right
          have := (ih a hlt ha).mp hrv
          rw [harg] at this
          rwa [ogGate_ogPos p g hmem] at this
      · intro hj
        rw [Finset.mem_union] at hj
        rcases hj with hj | hj
        · have ha : ovars p (arg0 p g) ≠ ∅ := Finset.ne_empty_of_mem hj
          have ha' : ovars p (arg0 p (ogGate p (ogPos p g hmem))) ≠ ∅ := hgt.symm ▸ ha
          have hj' : j ∈ ovars p (arg0 p (ogGate p (ogPos p g hmem))) := hgt.symm ▸ hj
          refine ⟨wireVtx p (arg0 p (ogGate p (ogPos p g hmem))) ha', ?_, ?_⟩
          · exact (mem_Bpreds p).mpr ⟨_, ha', Or.inl rfl, wireVtx_irrel p _ _ _⟩
          · exact (ih (arg0 p (ogGate p (ogPos p g hmem)))
              (show wIdx (arg0 p (ogGate p (ogPos p g hmem))) < wIdx (Wire.gate (inputCount := n) g) from by
                rw [hgt]; exact wIdx_arg0_lt p g) ha').mpr hj'
        · have ha : ovars p (arg1 p g) ≠ ∅ := Finset.ne_empty_of_mem hj
          have ha' : ovars p (arg1 p (ogGate p (ogPos p g hmem))) ≠ ∅ := hgt.symm ▸ ha
          have hj' : j ∈ ovars p (arg1 p (ogGate p (ogPos p g hmem))) := hgt.symm ▸ hj
          refine ⟨wireVtx p (arg1 p (ogGate p (ogPos p g hmem))) ha', ?_, ?_⟩
          · exact (mem_Bpreds p).mpr ⟨_, ha', Or.inr rfl, wireVtx_irrel p _ _ _⟩
          · exact (ih (arg1 p (ogGate p (ogPos p g hmem)))
              (show wIdx (arg1 p (ogGate p (ogPos p g hmem))) < wIdx (Wire.gate (inputCount := n) g) from by
                rw [hgt]; exact wIdx_arg1_lt p g) ha').mpr hj'


/-- The `B` representative of a row. -/
theorem B_repr_row (i : Fin (Arows p).card) :
    ∃ (v : Fin (B p).N), (B p).repr v = Amat p i := by
  have hmem := rowWire_mem p i
  simp only [Arows, Finset.mem_filter] at hmem
  obtain ⟨_, hne⟩ := hmem
  refine ⟨wireVtx p (rowWire p i) hne, ?_⟩
  funext j
  simp only [Lin.Circuit.repr]
  have hreach := reach_wireVtx p j (rowWire p i) hne
  by_cases h : j ∈ ovars p (rowWire p i)
  · rw [if_pos (hreach.mpr h)]; simp [Amat_apply, h]
  · rw [if_neg (fun hr => h (hreach.mp hr))]; simp [Amat_apply, h]

theorem B_computes : Lin.Computes (B p) (Amat p) :=
  fun i => B_repr_row p i


theorem B_equiv_le : (B p).equivComplexity ≤ (orGates p).card := by
  have hcomplex : (B p).complexity = (orGates p).card := B_N_sub p
  unfold Lin.Circuit.equivComplexity
  rw [hcomplex]
  -- equivComplexity = edgeCount - card; show edgeCount ≤ 2*card, so edgeCount - card ≤ card
  have hedge : (B p).edgeCount ≤ 2 * (orGates p).card := by
    rw [Lin.Circuit.edgeCount]
    have h2 : ∀ t, ((B p).preds t).length ≤ 2 := by
      intro t
      show (Bpreds p (Fin.cast (by rw [B_N_sub]) t)).length ≤ 2
      unfold Bpreds
      calc (([arg0 p (ogGate p (Fin.cast (by rw [B_N_sub]) t)), arg1 p (ogGate p (Fin.cast (by rw [B_N_sub]) t))]).filterMap
            (fun w => if h : ovars p w ≠ ∅ then some (wireVtx p w h) else none)).length
          ≤ [arg0 p (ogGate p (Fin.cast (by rw [B_N_sub]) t)),
             arg1 p (ogGate p (Fin.cast (by rw [B_N_sub]) t))].length := List.length_filterMap_le _ _
        _ = 2 := rfl
    calc (∑ t, ((B p).preds t).length) ≤ ∑ _t : Fin ((B p).N - n), 2 := Finset.sum_le_sum (fun t _ => h2 t)
      _ = 2 * ((B p).N - n) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      _ = 2 * (orGates p).card := by rw [show (B p).N - n = (orGates p).card from by rw [B_N]; omega]
  omega


noncomputable def andCard (p : Cslib.Circuits.Program signature n gc) : ℕ := by
  classical
  exact (Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and)).card

theorem Arows_card_le_and (p : Cslib.Circuits.Program signature n gc) :
    (Arows p).card ≤ 2 * andCard p := by
  classical
  have h1 : (Arows p).card ≤
      ((Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and)).biUnion
        (fun m => ({arg0 p m, arg1 p m} : Finset (Wire n gc)))).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have h2 : _ ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and),
      ({arg0 p m, arg1 p m} : Finset (Wire n gc)).card := Finset.card_biUnion_le
  have h3 : (∑ m ∈ Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and),
      ({arg0 p m, arg1 p m} : Finset (Wire n gc)).card) ≤
      ∑ _m ∈ Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and), 2 :=
    Finset.sum_le_sum (fun m _ => Finset.card_le_two)
  have h4 : (∑ _m ∈ Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and), (2:ℕ)) =
      2 * andCard p := by
    rw [andCard, Finset.sum_const, smul_eq_mul]; ring
  omega


end Box
theorem linComplexity_le_B (p : Cslib.Circuits.Program signature n gc) :
    Lin.linComplexity (Amat p) ≤ (B p).equivComplexity :=
  Nat.sInf_le ⟨B p, rfl, B_computes p⟩

theorem linComplexity_le_orCount (p : Cslib.Circuits.Program signature n gc) :
    Lin.linComplexity (Amat p) ≤ (orGates p).card :=
  (linComplexity_le_B p).trans (B_equiv_le p)

/-- The number of OR-gates is at most `gc` (total gates). -/
theorem orGates_card_le (p : Cslib.Circuits.Program signature n gc) : (orGates p).card ≤ gc := by
  classical
  unfold orGates
  calc ((Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.or)).filter
        (fun m => ovars p (Wire.gate m) ≠ ∅)).card
      ≤ (Finset.univ : Finset (Fin gc)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = gc := by rw [Finset.card_univ, Fintype.card_fin]



theorem andFilter_succ (q : Cslib.Circuits.Program signature n gc) (line : Cslib.Circuits.Line signature n gc) :
    andCard (q.gate line) = andCard q + (if isAnd line.op then 1 else 0) := by
  classical
  unfold andCard
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have h : ((q.gate line).lines i.castSucc).op = (q.lines i).op := by
      rw [Program.lines_gate_castSucc]; rfl
    rw [h]
  · rw [Program.lines_gate_last, show (line.mapWires Wire.Renaming.castSucc.apply).op = line.op from rfl]
    -- goal: (if line.op = and then 1 else 0) = if isAnd line.op then 1 else 0 (with isAnd Bool)
    generalize hh : line.op = op
    rw [hh] at *
    cases op <;> simp [isAnd] <;> rfl

theorem andCard_eq_programOpCount {gc : ℕ} (prog : Cslib.Circuits.Program signature n gc) :
    andCard prog = programOpCount isAnd prog := by
  classical
  induction prog with
  | empty => simp [andCard, programOpCount]
  | @gate gc q line ih =>
    rw [andFilter_succ, ih]
    rfl

theorem andCard_eq_circuitOpCount {m : ℕ} (c : Circuit n m) :
    andCard c.program = circuitOpCount isAnd c :=
  andCard_eq_programOpCount c.program

/-- The number of OR-gates (with nonempty ovars) plus the number of AND-gates is at most `gc`. -/
theorem orGates_andCard_le (p : Cslib.Circuits.Program signature n gc) :
    (orGates p).card + andCard p ≤ gc := by
  classical
  have horand : (Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.or)).card
      + (Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and)).card = gc := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin gc))) (p := fun m => (p.lines m).op = GateOp.or)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have hnot : (Finset.univ.filter (fun m : Fin gc => ¬ (p.lines m).op = GateOp.or)).card
        = (Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and)).card := by
      rw [show (Finset.univ.filter (fun m : Fin gc => ¬ (p.lines m).op = GateOp.or))
            = (Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and)) from by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases (p.lines a).op <;> simp <;> rfl]
    rw [hnot] at h; exact h
  have horle : (orGates p).card ≤ (Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.or)).card := by
    unfold orGates; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hand : andCard p = (Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and)).card := rfl
  omega

/-- The cost bound: `linComplexity (Amat p) + #AND ≤ gc`. -/
theorem linComplexity_add_andCard_le (p : Cslib.Circuits.Program signature n gc) :
    Lin.linComplexity (Amat p) + andCard p ≤ gc :=
  (Nat.add_le_add_right (linComplexity_le_orCount p) (andCard p)).trans (orGates_andCard_le p)

/-- **The `hmatrix` extraction.**  From a circuit `c` computing `T_n^2`, produce the extracted
matrix with all the required properties. -/
theorem hmatrix_extract (c : Circuit n 1) (hc : c.Computes interp (single (threshold n 2)))
    (hn : 2 ≤ n) :
    ∃ (mm : ℕ) (A : Lin.BMat mm n),
      mm ≤ 2 * circuitOpCount isAnd c ∧
      (∀ i, ∃ j, A i j = true) ∧ (∀ j, ∃ i, A i j = true) ∧
      Lin.RowsIncomparable (fun j i => A i j) ∧
      Lin.linComplexity A + circuitOpCount isAnd c ≤ c.size := by
  classical
  -- pval at output = threshold
  have hcomp : ∀ x, pval c.program (c.outputs ⟨0, by omega⟩) x = threshold n 2 x := by
    intro x
    show c.eval interp x ⟨0, by omega⟩ = threshold n 2 x
    have := hc x
    have : c.eval interp x = single (threshold n 2) x := this
    rw [this]; rfl
  refine ⟨(Arows c.program).card, Amat c.program, ?_, ?_, ?_, ?_, ?_⟩
  · -- mm ≤ 2 * L
    rw [← andCard_eq_circuitOpCount c]
    exact Arows_card_le_and c.program
  · intro i; exact Amat_no_zero_row c.program i
  · intro j; exact Amat_no_zero_col c.program (c.outputs ⟨0, by omega⟩) hn hcomp j
  · exact Amat_cols_incomparable c.program (c.outputs ⟨0, by omega⟩) hn hcomp
  · rw [← andCard_eq_circuitOpCount c]
    exact linComplexity_add_andCard_le c.program

end Extract
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting
variable {nc nr : ℕ}

noncomputable def opL {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr) : Finset (Fin nc) :=
  if h : 2 ≤ (rowSupport A i).card then C.support (opW (A := A) hbin hρ i h).1 else ∅
noncomputable def opR {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr) : Finset (Fin nc) :=
  if h : 2 ≤ (rowSupport A i).card then C.support (opW (A := A) hbin hρ i h).2 else ∅

theorem opL_eq {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) {i : Fin nr} (h2 : 2 ≤ (rowSupport A i).card) :
    opL (A := A) hbin hρ i = C.support (opW (A := A) hbin hρ i h2).1 := dite_eq_left h2
theorem opR_eq {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) {i : Fin nr} (h2 : 2 ≤ (rowSupport A i).card) :
    opR (A := A) hbin hρ i = C.support (opW (A := A) hbin hρ i h2).2 := dite_eq_left h2

theorem opL_nonempty {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) {i : Fin nr} (h2 : 2 ≤ (rowSupport A i).card) :
    (opL (A := A) hbin hρ i).Nonempty := by rw [opL_eq hbin hρ h2]; exact C.support_nonempty _
theorem opR_nonempty {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) {i : Fin nr} (h2 : 2 ≤ (rowSupport A i).card) :
    (opR (A := A) hbin hρ i).Nonempty := by rw [opR_eq hbin hρ h2]; exact C.support_nonempty _

theorem opL_ssubset {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) {i : Fin nr} (h2 : 2 ≤ (rowSupport A i).card) :
    opL (A := A) hbin hρ i ⊂ rowSupport A i := by
  rw [opL_eq hbin hρ h2]; exact (opW_spec (A := A) hbin hρ i h2).2.1
theorem opR_ssubset {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) {i : Fin nr} (h2 : 2 ≤ (rowSupport A i).card) :
    opR (A := A) hbin hρ i ⊂ rowSupport A i := by
  rw [opR_eq hbin hρ h2]; exact (opW_spec (A := A) hbin hρ i h2).2.2.1

theorem op_union {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) {i : Fin nr} (h2 : 2 ≤ (rowSupport A i).card) :
    opL (A := A) hbin hρ i ∪ opR (A := A) hbin hρ i = rowSupport A i := by
  rw [opL_eq hbin hρ h2, opR_eq hbin hρ h2]; exact opW_union hbin hρ i h2
theorem op_ne {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) {i : Fin nr} (h2 : 2 ≤ (rowSupport A i).card) :
    opL (A := A) hbin hρ i ≠ opR (A := A) hbin hρ i := by
  rw [opL_eq hbin hρ h2, opR_eq hbin hρ h2]; exact opW_supp_ne hbin hρ i h2

theorem opL_mem_operandSupports {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) {i : Fin nr} (h2 : 2 ≤ (rowSupport A i).card) :
    opL (A := A) hbin hρ i ∈ operandSupports hbin hρ := by
  rw [opL_eq hbin hρ h2, operandSupports, Finset.mem_biUnion]
  exact ⟨i, by rw [mem_heavyRows]; exact h2, by rw [dite_eq_left h2]; exact Finset.mem_insert_self _ _⟩
theorem opR_mem_operandSupports {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) {i : Fin nr} (h2 : 2 ≤ (rowSupport A i).card) :
    opR (A := A) hbin hρ i ∈ operandSupports hbin hρ := by
  rw [opR_eq hbin hρ h2, operandSupports, Finset.mem_biUnion]
  exact ⟨i, by rw [mem_heavyRows]; exact h2, by rw [dite_eq_left h2]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))⟩

theorem opL_mem_B1 {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) {i : Fin nr} (h2 : 2 ≤ (rowSupport A i).card)
    (hc : 2 ≤ (opL (A := A) hbin hρ i).card) : opL (A := A) hbin hρ i ∈ B1 hbin hρ := by
  rw [B1, Finset.mem_filter]; exact ⟨opL_mem_operandSupports hbin hρ h2, hc⟩
theorem opR_mem_B1 {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) {i : Fin nr} (h2 : 2 ≤ (rowSupport A i).card)
    (hc : 2 ≤ (opR (A := A) hbin hρ i).card) : opR (A := A) hbin hρ i ∈ B1 hbin hρ := by
  rw [B1, Finset.mem_filter]; exact ⟨opR_mem_operandSupports hbin hρ h2, hc⟩

/-- The rows of `A` of the form `σ ∨ e` (`e = {c}`, `c ∉ σ`): the paper's family with common part `σ`. -/
def famRows (A : BMat nr nc) (σ : Finset (Fin nc)) : Finset (Fin nr) :=
  Finset.univ.filter (fun i => ∃ c : Fin nc, c ∉ σ ∧ rowSupport A i = insert c σ)

@[simp] theorem mem_famRows (A : BMat nr nc) (σ : Finset (Fin nc)) (i : Fin nr) :
    i ∈ famRows A σ ↔ ∃ c : Fin nc, c ∉ σ ∧ rowSupport A i = insert c σ := by
  simp only [famRows, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The unordered pair of operand supports, as a plain function (junk on non-heavy rows). -/
noncomputable def opPairF {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) (i : Fin nr) : Finset (Finset (Fin nc)) :=
  {opL (A := A) hbin hρ i, opR (A := A) hbin hρ i}

theorem opPairF_eq {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) {i : Fin nr} (h2 : 2 ≤ (rowSupport A i).card) :
    opPairF hbin hρ i = opPair hbin hρ i h2 := by
  rw [opPairF, opPair, opL_eq hbin hρ h2, opR_eq hbin hρ h2]

theorem opPairF_injOn {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    Set.InjOn (opPairF hbin hρ) ↑(heavyRows A) := by
  intro i hi j hj heq
  have h2i : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp (by simpa using hi)
  have h2j : 2 ≤ (rowSupport A j).card := (mem_heavyRows A j).mp (by simpa using hj)
  rw [opPairF_eq hbin hρ h2i, opPairF_eq hbin hρ h2j] at heq
  exact opPair_inj hinc hbin hρ h2i h2j heq

end Counting
end Circuit
end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Extract
/-- A wire is an **OR-sum of variables**: all its OR-leaves are variable leaves. -/
def IsOrSum {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (w : Wire n gc) : Prop :=
  ∀ L ∈ oleaves p w, ∃ j : Fin n, L = Sum.inl j

/-- For an OR-sum wire, its value is `true` iff one of the variables in `ovars` is `true`. -/
theorem pval_orSum {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) {w : Wire n gc}
    (hw : IsOrSum p w) (x : Fin n → Bool) :
    pval p w x = true ↔ ∃ j ∈ ovars p w, x j = true := by
  rw [expand]
  constructor
  · rintro ⟨L, hL, hx⟩
    obtain ⟨j, rfl⟩ := hw L hL
    exact ⟨j, (mem_ovars p w j).mpr hL, hx⟩
  · rintro ⟨j, hj, hx⟩
    exact ⟨Sum.inl j, (mem_ovars p w j).mp hj, hx⟩

/-- The output wire of a circuit computing `T_n^2` (`n ≥ 2`) has empty `ovars`: it cannot have a
variable as an OR-leaf, since that would make it `true` at a weight-`1` input. -/
theorem ovars_output_empty {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) :
    ovars p o = ∅ := by
  by_contra hne
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have h1 : pval p o (bIndicator ({j} : Finset (Fin n))) = true :=
    pval_true_of_mem p o j _ hj (by simp [bIndicator_apply])
  rw [hcomp, threshold_two_one hn j] at h1
  exact absurd h1 (by simp)

/-- The `k`-th argument wire (`k : Fin 2`) of a gate. -/
def argW {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc) (k : Fin 2) :
    Wire n gc := if k = 0 then arg0 p g else arg1 p g

@[simp] theorem argW_zero {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc) :
    argW p g 0 = arg0 p g := by simp [argW]

@[simp] theorem argW_one {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc) :
    argW p g 1 = arg1 p g := by simp [argW]
end Extract
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Extract
/-- If a variable `a` occurs in both arguments of an `∧`-gate `g`, then `g` is true at the
weight-`1` input `{a}`. -/
theorem gate_true_of_both_args {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (hand : (p.lines g).op = GateOp.and) {a : Fin n}
    (h0 : a ∈ ovars p (argW p g 0)) (h1 : a ∈ ovars p (argW p g 1)) :
    pval p (Wire.gate g) (bIndicator ({a} : Finset (Fin n))) = true := by
  rw [pval_gate_and p g hand, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · have := pval_true_of_mem p (argW p g 0) a (bIndicator ({a} : Finset (Fin n))) h0 (by simp)
    simpa using this
  · have := pval_true_of_mem p (argW p g 1) a (bIndicator ({a} : Finset (Fin n))) h1 (by simp)
    simpa using this

/-- If `g` is an OR-leaf of the output `o` and `g` is true at `x`, then `o` is true at `x`. -/
theorem output_true_of_orleaf {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (g : Fin gc) (x : Fin n → Bool)
    (hmem : Sum.inr g ∈ oleaves p o) (hval : pval p (Wire.gate g) x = true) :
    pval p o x = true :=
  (expand p o x).mpr ⟨Sum.inr g, hmem, hval⟩

/-- **In a `T_n^2` circuit, an `∧`-gate whose two arguments share a variable `a` cannot be an
OR-leaf of the output.** -/
theorem both_args_gate_not_orleaf {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) (g : Fin gc)
    (hand : (p.lines g).op = GateOp.and) {a : Fin n}
    (h0 : a ∈ ovars p (argW p g 0)) (h1 : a ∈ ovars p (argW p g 1)) :
    Sum.inr g ∉ oleaves p o := by
  intro hmem
  have htrue := gate_true_of_both_args p g hand h0 h1
  have hout := output_true_of_orleaf p o g _ hmem htrue
  rw [hcomp, threshold_two_one hn a] at hout
  exact absurd hout (by simp)
end Extract
end ThreshMon

open Cslib.Circuits
namespace ThreshMon
namespace Extract
/-- In a `T_n^2` circuit, no **live** (OR-leaf) `∧`-gate is true at a singleton `{a}`: it would make
the output true there. -/
theorem live_and_not_true_singleton {n gc : ℕ} {p : Cslib.Circuits.Program signature n gc}
    (o : Wire n gc) (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {k : Fin gc} (hlive : Sum.inr k ∈ oleaves p o) {a : Fin n}
    (htrue : pval p (Wire.gate k) (bIndicator ({a} : Finset (Fin n))) = true) : False := by
  have hout := output_true_of_orleaf p o k _ hlive htrue
  rw [hcomp, threshold_two_one hn a] at hout
  exact absurd hout (by simp)

/-- **A live `∧`-gate true at `{a,b}` (`a ≠ b`) with `a`/`b` in each argument separates them.**
If some argument contains only `a` (both args `a`), the gate is true at singleton `{a}`, impossible for
a live gate; similarly for `b`.  So the two arguments hold `a` and `b` in opposite positions. -/
theorem live_sep_of_arg_mem {n gc : ℕ} {p : Cslib.Circuits.Program signature n gc} (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {a b : Fin n} (hab : a ≠ b) {k : Fin gc} (hand : (p.lines k).op = GateOp.and)
    (hlive : Sum.inr k ∈ oleaves p o)
    (h0 : a ∈ ovars p (argW p k 0) ∨ b ∈ ovars p (argW p k 0))
    (h1 : a ∈ ovars p (argW p k 1) ∨ b ∈ ovars p (argW p k 1)) :
    (a ∈ ovars p (argW p k 0) ∧ b ∈ ovars p (argW p k 1)) ∨
      (a ∈ ovars p (argW p k 1) ∧ b ∈ ovars p (argW p k 0)) := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exfalso
    exact live_and_not_true_singleton o hn hcomp hlive (gate_true_of_both_args p k hand h0 h1)
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h1, h0⟩
  · exfalso
    exact live_and_not_true_singleton o hn hcomp hlive (gate_true_of_both_args p k hand h0 h1)
end Extract
end ThreshMon
