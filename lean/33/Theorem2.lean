/-
Copyright (c) 2026 ReasLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ThreshMon.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.GetD
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/- NOTE: the shared row-gate / operand-support machinery used by both Theorem 2 and Theorem 3
now lives in `ThreshMon/Basic.lean` (`ThreshMon.Lin.*`, `ThreshMon.Extract.*`). -/

/-!
# Lemma 1 of Section 3: a lower bound for linear `{∨}`-complexity

Section 3 of Sergeev's paper proves a lower bound on the linear complexity `C⁺(A)` of a Boolean
matrix `A` (size `n × m`, `m < n`) that has no zero columns and pairwise incomparable rows:

  `C⁺(A) ≥ n − m + √(2(n − m))`.

The proof counts "branching" gates.  For every row of weight `≥ 2` we find a *row gate*: a vertex
whose support is exactly that row, becoming non-trivial (fan-in `≥ 2`).  Distinct rows give distinct
row gates (rows are incomparable, so no gate is shared).  Moreover each row gate, since it is
maximal among the branching vertices computing that row, has all its predecessors of *proper* support,
so it splits into two distinct non-empty proper operand supports.  Distinct rows give distinct operand
*pairs*, forcing `β(β-1)/2 ≥ n − q` where `β` is the number of distinct operand supports and `q` the
number of weight-`1` rows.  Weight-`1` operands avoid the unit columns, so at most `m − q` of them;
this yields the bound.  The remaining operand supports (weight `≥ 2`) each need their own branching
gate, disjoint from the row gates, giving the extra `√(2(n−q))` term.

## Model

`C⁺(A)` is `linComplexity A`, the minimal *equivalent complexity* `#edges − #gates`
(`equivComplexity`) of a `{∨}`-circuit computing `A`.  A gate of fan-in `d` costs `d − 1`, so
`equivComplexity` counts binary `∨`-gates, matching the paper.  We work with general fan-in circuits;
the counting argument is phrased directly in terms of `Σ (fan-in − 1)`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open scoped BigOperators



/-! ### Arithmetic: `√(2H) ≤ β − 1/2` when `H ≤ β.choose 2` -/

namespace ThreshMon
namespace Lin

theorem sqrt_two_choose (β H : ℕ) (hβ1 : 1 ≤ β) (h : H ≤ β.choose 2) :
    Real.sqrt (2 * H) ≤ (β : ℝ) - 1/2 := by
  have h2 : (β.choose 2 : ℕ) = β * (β - 1) / 2 := Nat.choose_two_right β
  rw [h2] at h
  have hle : 2 * H ≤ β * (β - 1) := by
    have : (β * (β - 1)) / 2 * 2 ≤ β * (β - 1) := Nat.div_mul_le_self _ _
    omega
  have hb1 : ((β - 1 : ℕ) : ℝ) = (β:ℝ) - 1 := by rw [Nat.cast_sub hβ1]; norm_num
  have hrhs : ((β*(β-1):ℕ):ℝ) = (β:ℝ) * ((β:ℝ) - 1) := by rw [Nat.cast_mul, hb1]
  have hcast : (2*H:ℝ) ≤ (β:ℝ) * ((β:ℝ) - 1) := by
    have hc : ((2*H:ℕ):ℝ) ≤ ((β*(β-1):ℕ):ℝ) := by exact_mod_cast hle
    rw [hrhs] at hc; push_cast at hc ⊢; linarith
  have key : (2*H:ℝ) ≤ ((β:ℝ)-1/2)^2 := by nlinarith
  have hhalf : (0:ℝ) ≤ (β:ℝ) - 1/2 := by
    have : (1:ℝ) ≤ (β:ℝ) := by exact_mod_cast hβ1
    linarith
  calc Real.sqrt (2*H) ≤ Real.sqrt (((β:ℝ)-1/2)^2) := Real.sqrt_le_sqrt key
    _ = (β:ℝ) - 1/2 := Real.sqrt_sq hhalf

end Lin
end ThreshMon

/-! ### Assembly of the binary linear lower bound -/

namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting

variable {nc nr : ℕ}

/-- **Lemma 1 (binary form).**  For a binary `{∨}`-circuit `C` computing a Boolean matrix with no
zero columns, pairwise incomparable rows, and `nc < nr`, the number of gates satisfies
`(#rows − #cols) + √(2 (#rows − #cols)) ≤ complexity C`. -/
theorem binary_lower_bound {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    (hcol : ∀ j, ∃ i, A i j = true) (hnr2 : 2 ≤ nr) (hnr : nc < nr) :
    ((nr - nc : ℕ) : ℝ) + Real.sqrt (2 * ((nr - nc : ℕ) : ℝ)) ≤ (C.complexity : ℝ) := by
  classical
  have hnr1 : 1 < nr := by omega
  have hnz : ∀ i, rowSupport A i ≠ ∅ := fun i => no_zero_row hinc hnr1 i
  have hHL : (heavyRows A).card + (lightRows A).card = nr := heavy_add_light hnz
  have hB : (B0 hbin hρ).card + (B1 hbin hρ).card = (operandSupports hbin hρ).card :=
    B0_B1_card hbin hρ
  have hB0 : (B0 hbin hρ).card ≤ nc - (lightRows A).card := B0_card_le hinc hbin hρ
  have hgate : (heavyRows A).card + (B1 hbin hρ).card ≤ C.N - nc :=
    heavy_add_B1_le_gates hinc hbin hρ
  have hHle : (heavyRows A).card ≤ (operandSupports hbin hρ).card.choose 2 := by
    have h := opPair_injOn_heavy hinc hbin hρ
    rw [Finset.card_powersetCard] at h
    exact h
  have hcomplex : C.complexity = C.N - nc := rfl
  have hqnc : (lightRows A).card ≤ nc := by
    have huc : (unitColumns A).card = (lightRows A).card := unitColumns_card (A := A) hinc
    rw [← huc]
    have hle : (unitColumns A).card ≤ (Finset.univ : Finset (Fin nc)).card :=
      Finset.card_le_card (Finset.subset_univ (unitColumns A))
    rw [Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  -- numeric core
  have hmain : nr - nc + (operandSupports hbin hρ).card ≤ C.N - nc := by
    -- H + q = nr, b0 + b1 = β, b0 ≤ nc - q, H + b1 ≤ CN
    have h1 : (heavyRows A).card + (lightRows A).card = nr := hHL
    have h2 : (B0 hbin hρ).card + (B1 hbin hρ).card = (operandSupports hbin hρ).card := hB
    have h3 : (B0 hbin hρ).card ≤ nc - (lightRows A).card := hB0
    have h4 : (heavyRows A).card + (B1 hbin hρ).card ≤ C.N - nc := hgate
    -- b0 ≤ β
    omega
  have hβnum : nr - nc ≤ (operandSupports hbin hρ).card.choose 2 := by
    have hqle : (lightRows A).card ≤ nc := hqnc
    have h1 : nr - (lightRows A).card ≤ (operandSupports hbin hρ).card.choose 2 := by
      have := hHL; omega
    omega
  have hbβ : 1 ≤ (operandSupports hbin hρ).card := by
    rcases Nat.eq_zero_or_pos (operandSupports hbin hρ).card with h0 | hpos
    · rw [h0] at hβnum; simp at hβnum; omega
    · omega
  have hβlower : Real.sqrt (2 * (((nr - nc : ℕ) : ℝ))) ≤ ((operandSupports hbin hρ).card : ℝ) := by
    have hsq : Real.sqrt (2 * (((nr - nc : ℕ) : ℝ))) ≤ ((operandSupports hbin hρ).card : ℝ) - 1/2 :=
      sqrt_two_choose (operandSupports hbin hρ).card (nr - nc) hbβ hβnum
    have : ((operandSupports hbin hρ).card : ℝ) - 1/2 ≤ ((operandSupports hbin hρ).card : ℝ) := by norm_num
    linarith
  have hmainR : ((nr - nc : ℕ) : ℝ) + ((operandSupports hbin hρ).card : ℝ) ≤ ((C.N - nc : ℕ) : ℝ) := by
    have hc : ((nr - nc + (operandSupports hbin hρ).card : ℕ) : ℝ) ≤ (((C.N - nc : ℕ)) : ℝ) := by
      exact_mod_cast hmain
    rw [Nat.cast_add] at hc
    exact hc
  calc ((nr - nc : ℕ) : ℝ) + Real.sqrt (2 * (((nr - nc : ℕ) : ℝ)))
      ≤ ((nr - nc : ℕ) : ℝ) + ((operandSupports hbin hρ).card : ℝ) := by linarith
    _ ≤ ((C.N - nc : ℕ) : ℝ) := hmainR
    _ = (C.complexity : ℝ) := by rw [hcomplex]

end Counting
end Circuit
end Lin
end ThreshMon

/-! ### The binary linear complexity and Lemma 1 -/

namespace ThreshMon
namespace Lin
namespace Circuit

variable {nc nr : ℕ}

/-- The binary linear complexity `C⁺(A)`: the least number of binary `∨`-gates over binary
`{∨}`-circuits computing `A`.  Binarization shows this coincides with `linComplexity A`
(`equivComplexity` of unbounded circuits), because `equivComplexity = Σ(fan-in − 1)` is precisely
the number of binary `∨`-gates. -/
noncomputable def binaryComplexity {m nn : ℕ} (A : BMat m nn) : ℕ :=
  sInf { k | ∃ C : Circuit nn, C.IsBinary ∧ C.complexity = k ∧ Computes C A }

end Circuit
end Lin
end ThreshMon

/-! ### Binarization: block layout of binary gates -/


/-! ### The vertex map `rootOf` -/


/-! ### Lemma 1 for binary circuits (the paper's `C⁺`) -/

namespace ThreshMon
namespace Lin
namespace Circuit

variable {nc nr : ℕ}

/-- **Lemma 1** (Sergeev, Section 3), binary-circuit form.  Let `A` be a Boolean matrix with no zero
column, pairwise incomparable rows, and more rows than columns (`nc < nr`).  Then any binary
`{∨}`-circuit `C` computing `A` has at least `(nr − nc) + √(2(nr − nc))` gates.  Since `C⁺` measures
binary `∨`-gates, this is the paper's bound `C⁺(A) ≥ n − m + √(2(n − m))`. -/
theorem lemma1_binary {A : BMat nr nc} (hinc : RowsIncomparable A)
    (hcol : ∀ j : Fin nc, ∃ i : Fin nr, A i j = true)
    (hnr2 : 2 ≤ nr) (hnr : nc < nr)
    {C : Circuit nc} (hbin : C.IsBinary) (hC : Computes C A) :
    ((nr - nc : ℕ) : ℝ) + Real.sqrt (2 * ((nr - nc : ℕ) : ℝ)) ≤ (C.complexity : ℝ) := by
  obtain ⟨ρ, hρ⟩ := exists_repr_of_computes C A hC
  exact Counting.binary_lower_bound hinc hbin hρ hcol hnr2 hnr

end Circuit
end Lin
end ThreshMon

/-! ### Binarization bridge: `linComplexity` lower bound -/



namespace ThreshMon
namespace Lin
namespace Circuit
variable {n : ℕ}

-- binar equivComplexity: (binar).equivComplexity = (binar).complexity (binary) = equivComplexity C
theorem binar_equivComplexity (C : Circuit n) :
    (C.binar).equivComplexity = C.equivComplexity := by
  rw [equivComplexity_of_binary (C.binar) (binar_isBinary C), binar_complexity]

end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
variable {nc nr : ℕ}

/-- **Lemma 1** (Sergeev, Section 3): for a Boolean matrix with no zero column, pairwise
incomparable rows, and more rows than columns, `C⁺(A) ≥ (nr − nc) + √(2(nr − nc))`, where `C⁺` is
`linComplexity` (the `equivComplexity` of `{∨}`-circuits). -/
theorem lemma1 {A : BMat nr nc} (hinc : RowsIncomparable A)
    (hcol : ∀ j : Fin nc, ∃ i : Fin nr, A i j = true)
    (hnr2 : 2 ≤ nr) (hnr : nc < nr) :
    ((nr - nc : ℕ) : ℝ) + Real.sqrt (2 * ((nr - nc : ℕ) : ℝ)) ≤ (linComplexity A : ℝ) := by
  classical
  have hnr1 : 1 < nr := by omega
  -- nonempty set of circuits: star circuit computes A (has no zero rows)
  have hrow : ∀ i : Fin nr, ∃ j, A i j = true := by
    intro i
    have hne := MatrixFacts.no_zero_row hinc hnr1 i
    obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hne
    rw [mem_rowSupport] at hj; exact ⟨j, hj⟩
  have hne : { k | ∃ C : Circuit nc, C.equivComplexity = k ∧ Computes C A }.Nonempty :=
    ⟨_, Circuit.star A hrow, rfl, Circuit.star_computes A hrow⟩
  obtain ⟨C, hCeq, hCcomp⟩ := Nat.sInf_mem hne
  have hbinc : Computes C.binar A := binar_computes C A hCcomp
  have hbinb := lemma1_binary hinc hcol hnr2 hnr (binar_isBinary C) hbinc
  rw [binar_complexity] at hbinb
  have : linComplexity A = C.equivComplexity := hCeq.symm
  rw [this]
  exact hbinb

end Circuit
end Lin
end ThreshMon

/-!
# Sergeev's Theorem 2: a lower bound for `C(T_n^2)`

Theorem 2 of Section 3 reads

  `C(T_n^2) ≥ 2n + Ω(√n)`   (statement (i)),

with the explicit refinement `C(T_n^2) ≥ 2n + √(2n − 4)/3 − 19/6` (statement (ii)).  This file
formalises **statement (i)**, following paragraph ii) of the paper's proof.

## The reduction in paragraph ii)

Fix an arbitrary `{∧,∨}`-circuit `c` computing `T_n^2`.  Write `L` for its number of AND-gates.  The
sub-circuit of OR-gates computes Boolean sums of the variables; it is an OR-linear circuit for a
matrix `A₀` of size `2L × (n + L)`, and `C⁺(A₀) + L ≤ c.size`.  Paragraph ii) invokes two
a-priori lower bounds on `c`:

* **Yao's universal OR-gate bound** `horBound`: `c` has at least `2n − 4` OR-gates.  Since
  `c.size = (#OR) + L`, this gives `2n + L − 4 ≤ c.size`.
* **the OR-matrix extraction** `hmatrix`: when `2L < n`, there is a Boolean matrix `A` of `mm ≤ 2L`
  columns (the variables) whose `Aᵀ` has no zero column and pairwise incomparable rows (paragraphs
  i)–iii), with `C⁺(A) + L ≤ c.size`.  From this `derive_matrix_bound` obtains
  `2n − 3L + √(2(n − 2L)) ≤ c.size` by `matrix_lower_bound` (Lemma 1 applied to `Aᵀ` plus the
  transposition principle (8)), and `C⁺(A) ≤ C⁺(A₀)`.

The paper then observes `C(T_n^2) ≥ min_L max{2n + L − 4, 2n − 3L + √(2(n − 2L))}`, whose minimum is
attained at `L ≈ √(n/8)` and equals `2n + √n/8 − O(1)`.  We formalise exactly this minimisation:

  `2n + √n/8 − 4 ≤ c.size`  for every computing circuit `c`,

which is `C(T_n^2) ≥ 2n + Ω(√n)` with the explicit constant `1/8`.

## Contents

* gate counting on the CSLib monotone-circuit model: `programOpCount`, `circuitOpCount`, the split
  `c.size = circuitOpCount isAnd c + circuitOpCount isOr c` (`size_eq_and_add_or`);
* the real-analytic min–max core `theorem2_minmax` and its arithmetic assembly `theorem2_arith`;
* the matrix arm `matrix_lower_bound` (Lemma 1 + transposition);
* **statement (i)** `theorem2_i` (paragraph ii) reduction).

## Scope

`theorem2_i` keeps two inputs as explicit hypotheses: `horBound` (Yao's OR-gate bound) and `hmatrix`
(the OR-matrix extraction of paragraphs i)–iii).  The matrix extraction is proved constructivelyn
 (`Extract.hmatrix_extract`) and supplied in
`theorem2_i_unconditional`, which supplies `horBound` (from Yao) and `hmatrix` (from the
extraction), leaving no hypotheses.
Everything connecting them — the gate-count split, the derivation of the numeric matrix bound from
the extracted matrix via Lemma 1 and the transposition principle, and the min–max optimisation — is
proved unconditionally from the definitions.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open Cslib.Circuits
namespace ThreshMon


/-! ### Real-analytic core of paragraph ii) -/

/-- `√n ≤ n` for a natural `n ≥ 1`. -/
theorem sqrt_nat_le_self (n : ℕ) (hn : 1 ≤ n) : Real.sqrt (n:ℝ) ≤ (n:ℝ) := by
  have hn0 : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hle : (n:ℝ) ≤ (n:ℝ)*(n:ℝ) := by nlinarith
  calc Real.sqrt (n:ℝ) ≤ Real.sqrt ((n:ℝ)*(n:ℝ)) := Real.sqrt_le_sqrt hle
    _ = (n:ℝ) := Real.sqrt_mul_self hn0

/-- The min–max lower bound underlying paragraph ii): for real `L ≥ 0` with `2L < n`,
`2n + √n/8 − 4 ≤ max(2n + L − 4, 2n − 3L + √(2(n − 2L)))`. -/
theorem theorem2_minmax (n : ℕ) (hn : 1 ≤ n) (L : ℝ) (hL0 : 0 ≤ L) (hL : 2*L < (n:ℝ)) :
    2*(n:ℝ) + Real.sqrt (n:ℝ)/8 - 4 ≤
      max (2*(n:ℝ) + L - 4) (2*(n:ℝ) - 3*L + Real.sqrt (2*((n:ℝ) - 2*L))) := by
  have hn0 : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hsle : Real.sqrt (n:ℝ) ≤ (n:ℝ) := sqrt_nat_le_self n hn
  have hsn : (0:ℝ) ≤ Real.sqrt (n:ℝ) := Real.sqrt_nonneg _
  by_cases hcase : L ≤ Real.sqrt (n:ℝ)/8
  · apply le_max_of_le_right
    have h4L : 4*L ≤ (n:ℝ) := by
      have : 4*L ≤ Real.sqrt (n:ℝ)/2 := by linarith
      nlinarith [this, hsle]
    have harg_ge : (n:ℝ) ≤ 2*((n:ℝ) - 2*L) := by nlinarith [h4L]
    have hsqrt_ge : Real.sqrt (n:ℝ) ≤ Real.sqrt (2*((n:ℝ) - 2*L)) := Real.sqrt_le_sqrt harg_ge
    have h3L : 3*L ≤ 3*(Real.sqrt (n:ℝ)/8) := by linarith
    linarith [h3L, hsqrt_ge, hsn]
  · push Not at hcase
    apply le_max_of_le_left
    linarith [hcase]

/-- **Arithmetic assembly of paragraph ii).**  For a circuit of size `sz` with `ORAND` OR-gates and
`AND` AND-gates, whose OR-gate count respects the universal bound `2n − 4` and whose size respects
the matrix lower bound `2n − 3·AND + √(2(n − 2·AND))` whenever `2·AND < n`, we obtain
`2n + √n/8 − 4 ≤ sz`.  This is exactly the `min_L max{…}` step of the proof. -/
theorem theorem2_arith (n : ℕ) (hn : 2 ≤ n) (sz ORAND AND : ℕ)
    (hOR : 2*n - 4 ≤ ORAND)
    (hsum : sz = ORAND + AND)
    (hmat : 2*AND < n →
      2*(n:ℝ) - 3*(AND:ℝ) + Real.sqrt (2*((n:ℝ) - 2*(AND:ℝ))) ≤ (sz:ℝ)) :
    2*(n:ℝ) + Real.sqrt (n:ℝ)/8 - 4 ≤ (sz:ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have h2n : ((2*n - 4 : ℕ):ℝ) = 2*(n:ℝ) - 4 := by
    have : 4 ≤ 2*n := by omega
    push_cast [this]; ring
  have hORr : (2:ℝ)*(n:ℝ) - 4 ≤ (ORAND:ℝ) := by
    have h' : ((2*n-4:ℕ):ℝ) ≤ (ORAND:ℝ) := by exact_mod_cast hOR
    rw [h2n] at h'; exact h'
  rcases lt_or_ge (2*AND) n with hlt | hge
  · have hmat' := hmat hlt
    have hsz1 : 2*(n:ℝ) + (AND:ℝ) - 4 ≤ (sz:ℝ) := by
      have hszr : (sz:ℝ) = (ORAND:ℝ) + (AND:ℝ) := by rw [hsum]; push_cast; ring
      linarith [hORr, hszr]
    have hLr : 2*(AND:ℝ) < (n:ℝ) := by exact_mod_cast hlt
    have hAND0 : (0:ℝ) ≤ (AND:ℝ) := by positivity
    have hmm := theorem2_minmax n hn1 (AND:ℝ) hAND0 hLr
    have hmaxle : max (2*(n:ℝ) + (AND:ℝ) - 4)
        (2*(n:ℝ) - 3*(AND:ℝ) + Real.sqrt (2*((n:ℝ) - 2*(AND:ℝ)))) ≤ (sz:ℝ) :=
      max_le hsz1 hmat'
    linarith [hmm, hmaxle]
  · have hANDhalf : (n:ℝ)/2 ≤ (AND:ℝ) := by
      have : (n:ℝ) ≤ 2*(AND:ℝ) := by exact_mod_cast hge
      linarith
    have hszr : (sz:ℝ) = (ORAND:ℝ) + (AND:ℝ) := by rw [hsum]; push_cast; ring
    have hn2 : Real.sqrt (n:ℝ)/8 ≤ (n:ℝ)/2 := by
      have : Real.sqrt (n:ℝ) ≤ (n:ℝ) := sqrt_nat_le_self n hn1
      linarith
    linarith [hORr, hANDhalf, hszr, hn2]

/-! ### Matrix arm: Lemma 1 + transposition give the `2(n−m) + √(2(n−m))` bound -/

namespace Lin
namespace Circuit

/-- **Matrix lower bound.**  For a Boolean matrix `A` of size `m × n` (`m < n`) with no zero row,
no zero column, and pairwise incomparable *columns*, the linear complexity satisfies
`C⁺(A) ≥ 2(n − m) + √(2(n − m))`.  This is Lemma 1 applied to `Aᵀ` (whose rows are the columns of
`A`, hence incomparable) combined with the transposition principle `C⁺(A) = C⁺(Aᵀ) + n − m`. -/
theorem matrix_lower_bound {m n : ℕ} (A : BMat m n)
    (hrow : ∀ i : Fin m, ∃ j : Fin n, A i j = true)
    (hcol : ∀ j : Fin n, ∃ i : Fin m, A i j = true)
    (hincCols : RowsIncomparable (fun j i => A i j))
    (hn2 : 2 ≤ n) (hmn : m < n) :
    (2 * ((n - m : ℕ) : ℝ)) + Real.sqrt (2 * ((n - m : ℕ) : ℝ)) ≤ (linComplexity A : ℝ) := by
  set A' : BMat n m := fun j i => A i j with hA'
  have hcolA' : ∀ j : Fin m, ∃ i : Fin n, A' i j = true := hrow
  have hrowA' : ∀ i : Fin n, ∃ j : Fin m, A' i j = true := hcol
  have hL1 : ((n - m : ℕ) : ℝ) + Real.sqrt (2 * ((n - m : ℕ) : ℝ)) ≤ (linComplexity A' : ℝ) :=
    lemma1 hincCols hcolA' hn2 hmn
  have htr : linComplexity A' + n = linComplexity A + m := transpose_principle A hrow hcol
  have hsub : linComplexity A = linComplexity A' + (n - m) := by omega
  rw [hsub]
  push_cast
  have hnm : (0:ℝ) ≤ ((n-m:ℕ):ℝ) := by positivity
  linarith [hL1]

end Circuit
end Lin

/-! ### Statement (i): the paragraph ii) reduction -/

/-- **Matrix arm of paragraph ii).**  If, for a circuit whose AND-gate count is `L` and total size is
`sz`, there is an extracted Boolean matrix `A` of `mm ≤ 2L` columns (the variables), with no zero row,
no zero column, and pairwise incomparable rows of `Aᵀ`, whose linear complexity plus the `L` AND-gates
fits inside `sz`, then `sz` obeys the matrix lower bound `2n − 3L + √(2(n − 2L))` (for `2L < n`).  This
packages `C⁺(A) + L ≤ sz` with `matrix_lower_bound`. -/
theorem derive_matrix_bound (n L sz : ℕ) (hn : 2 ≤ n) (hLt : 2*L < n)
    (hex : ∃ (mm : ℕ) (A : Lin.BMat mm n),
        mm ≤ 2*L ∧
        (∀ i, ∃ j, A i j = true) ∧ (∀ j, ∃ i, A i j = true) ∧
        Lin.RowsIncomparable (fun j i => A i j) ∧
        Lin.linComplexity A + L ≤ sz) :
    2*(n:ℝ) - 3*(L:ℝ) + Real.sqrt (2*((n:ℝ) - 2*(L:ℝ))) ≤ (sz:ℝ) := by
  obtain ⟨mm, A, hmm2L, hrow, hcol, hinc, hcost⟩ := hex
  have hmm_lt : mm < n := by omega
  have hmlb := Lin.Circuit.matrix_lower_bound A hrow hcol hinc hn hmm_lt
  have hcostR : (Lin.linComplexity A : ℝ) + (L:ℝ) ≤ (sz:ℝ) := by exact_mod_cast hcost
  have harg : ((n - mm : ℕ) : ℝ) ≥ ((n - 2*L : ℕ) : ℝ) := by
    have : n - mm ≥ n - 2*L := by omega
    exact_mod_cast this
  have h2L : ((n - 2*L : ℕ) : ℝ) = (n:ℝ) - 2*(L:ℝ) := by
    have h2 : 2*L ≤ n := by omega
    rw [Nat.cast_sub h2]; push_cast; ring
  rw [h2L] at harg
  have hsqrt : Real.sqrt (2*((n - mm : ℕ):ℝ)) ≥ Real.sqrt (2*((n:ℝ) - 2*(L:ℝ))) := by
    apply Real.sqrt_le_sqrt
    nlinarith [harg]
  have step1 : 2*((n:ℝ) - 2*(L:ℝ)) + Real.sqrt (2*((n:ℝ) - 2*(L:ℝ))) ≤
      2*((n - mm : ℕ):ℝ) + Real.sqrt (2*((n - mm : ℕ):ℝ)) := by
    nlinarith [harg, hsqrt]
  linarith [hmlb, hcostR, step1]

/-- **Theorem 2 (i), as proved in paragraph ii).**  Every `{∧,∨}`-circuit `c` computing `T_n^2` has
size at least `2n + √n/8 − 4`.  The two a-priori inputs are those paragraph ii) invokes:

* `horBound`: Yao's universal bound — every such circuit has at least `2n − 4` OR-gates;
* `hmatrix`: the extracted OR-matrix (paragraphs i)–iii): when `2L < n` (with `L` the AND-gate
  count) there is a Boolean matrix `A` of `mm ≤ 2L` columns, no zero row, no zero column, pairwise
  incomparable rows of `Aᵀ`, and `C⁺(A) + L ≤ size`.  The numeric bound is derived from it through
  `matrix_lower_bound` (Lemma 1 + transposition principle) in `derive_matrix_bound`. -/
theorem theorem2_i (n : ℕ) (hn : 2 ≤ n)
    (horBound : ∀ c : Circuit n 1, c.Computes interp (single (threshold n 2)) →
      2 * n - 4 ≤ circuitOpCount isOr c)
    (hmatrix : ∀ c : Circuit n 1, c.Computes interp (single (threshold n 2)) →
      circuitOpCount isAnd c * 2 < n →
      ∃ (mm : ℕ) (A : Lin.BMat mm n),
        mm ≤ 2 * circuitOpCount isAnd c ∧
        (∀ i, ∃ j, A i j = true) ∧ (∀ j, ∃ i, A i j = true) ∧
        Lin.RowsIncomparable (fun j i => A i j) ∧
        Lin.linComplexity A + circuitOpCount isAnd c ≤ c.size)
    (c : Circuit n 1) (hc : c.Computes interp (single (threshold n 2))) :
    2*(n:ℝ) + Real.sqrt (n:ℝ)/8 - 4 ≤ (c.size:ℝ) := by
  set O := circuitOpCount isOr c with hO
  set L := circuitOpCount isAnd c with hL
  have hOR : 2*n - 4 ≤ O := by rw [hO]; exact horBound c hc
  have hsum : c.size = O + L := by rw [hO, hL]; have h := size_eq_and_add_or c; omega
  have hmat : 2*L < n →
      2*(n:ℝ) - 3*(L:ℝ) + Real.sqrt (2*((n:ℝ) - 2*(L:ℝ))) ≤ (c.size:ℝ) := by
    intro hlt
    have hlt' : circuitOpCount isAnd c * 2 < n := by
      have : L * 2 < n := by omega
      rwa [hL] at this
    obtain ⟨mm, A, hmm, hrow, hcol, hinc, hcost⟩ := hmatrix c hc hlt'
    have hmm' : mm ≤ 2*L := by rw [← hL] at hmm; exact hmm
    have hcost' : Lin.linComplexity A + L ≤ c.size := by rw [← hL] at hcost; exact hcost
    exact derive_matrix_bound n L c.size hn hlt ⟨mm, A, hmm', hrow, hcol, hinc, hcost'⟩
  exact theorem2_arith n hn c.size O L hOR hsum hmat

end ThreshMon


/-!
# OR-subcircuit extraction for Theorem 2 (`hmatrix`)

The proof of Theorem 2(i) invokes (`hmatrix`) the existence of a linear matrix extracted from the
OR-subcircuit of any `{∧,∨}`-circuit computing `T_n^2`.  This file discharges it constructively.

Given a monotone circuit `c` computing `T_n^2`, each input wire of an `∧`-gate computes, by
unfolding through `∨`-gates and stopping at `∧`-gates, a Boolean sum `g_{i,α}` of the input
variables.  The extracted matrix `A` records which variables occur in each `g_{i,α}`.  Its rows
number at most `2L` (two per `∧`-gate), it has no zero row (construction), no zero column, its
columns are pairwise incomparable, and the `∨`-subcircuit is a linear `{∨}`-circuit computing `A`
with `linComplexity A + L ≤ c.size`.

## Main results

* `hmatrix_extract`: the OR-matrix extraction — from a circuit computing `T_n^2` (`n ≥ 2`) produce
  a matrix `mm × n` with `mm ≤ 2·#AND`, no zero row, no zero column, pairwise incomparable rows of
  `Aᵀ`, and `linComplexity A + #AND ≤ c.size`;
* `cols_incomparable`: the columns of `Amat` are pairwise incomparable (the key argument, via the
  OR-leaf expansion `expand` and the shift induction `and_shift`);
* `Amat_no_zero_col`, `Amat_no_zero_row`, `Arows_card_le_and`: the row/column properties and the
  `mm ≤ 2·#AND` bound;
* `reach_wireVtx`: `j` reaches the `∨`-subcircuit vertex of wire `w` iff `j ∈ ovars w`;
* `linComplexity_add_andCard_le`: `linComplexity A + #AND ≤ c.size`.

## The variable semantics

* `pval p w x`: the Boolean value of wire `w` at input `x`;
* `oleaves p w`: the OR-leaves reachable from `w` (variables as `Sum.inl`, `∧`-gates as
  `Sum.inr`), obtained by descending through `∨`-gates only;
* `ovars p w`: the *variables* among those OR-leaves — the row of the extracted matrix;
* `expand`: `pval p w x = true` iff one of the OR-leaf values of `w` is true.

## Reference

Sergeev, *On the complexity of monotone circuits for threshold symmetric Boolean functions*,
proof of Theorem 2, paragraphs i)–iii).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

open Cslib.Circuits
namespace ThreshMon

/-! ### Unconditional Theorem 2(i)

`theorem2_i` takes Yao's OR-gate bound `horBound` and the matrix extraction `hmatrix` as hypotheses.
Both are now proved — `horBound` in `ThreshMon.Basic` (`ThreshMon.Yao.horBound_cslib`, Wegener's
`C∨(T_n^2) ≥ 2n − 4`) and `hmatrix` here in `Extract.hmatrix_extract` — so statement (i) drops all
extra assumptions. -/

/-- **Theorem 2(i), unconditional.**  Every `{∧,∨}`-circuit `c` computing `T_n^2` (`n ≥ 2`) has size
at least `2n + √n/8 − 4`. -/
theorem theorem2_i_unconditional (n : ℕ) (hn : 2 ≤ n) (c : Circuit n 1)
    (hc : c.Computes interp (single (threshold n 2))) :
    2*(n:ℝ) + Real.sqrt (n:ℝ)/8 - 4 ≤ (c.size:ℝ) :=
  theorem2_i n hn (fun c hc => Yao.horBound_cslib n hn c hc)
    (fun c hc _ => Extract.hmatrix_extract c hc hn) c hc

end ThreshMon


/-!
# Sergeev's Theorem 2(ii): the refined lower bound `C(T_n^2) ≥ 2n + √(2n−4)/3 − 19/6`

This file formalises statement (ii) of Theorem 2, following paragraphs iii)–vi) of the paper's
proof.  The full arithmetic/analytic reduction and the refined Lemma 1 are proved here,
`sorry`-free and axiom-clean.  The OR-combinatorial content of parts iii)–v) is also proved here; the final unconditional
statement is `theorem2_ii_unconditional` at the end of the file.  The intermediate shells take the
parts iv)–v) count as a hypothesis `hrefined` and only structure the proof.

## Two arithmetic assemblies (equivalent reductions)

Both reach the target `2n + √(2n−4)/3 − 19/6`:

* **transposition route** (`theorem2_ii_arith2`, `part6_pointwise2`): the refined bound
  `2n − 2L − 1/2 + √(2(n−2L) + (L−1/2)²) ≤ sz` for `2L < n`, together with Yao's `2n−4` OR-bound;
* **part (iii) route** (`theorem2_ii_arith`, `part6_pointwise`): the refined bound
  `2n − L − 3/2 + √(2n + L² − 5L + 1/4) ≤ sz`, per the paper's exact `min_L max{…}` formula.

## Refined Lemma 1

* `refined_lemma1_arith`: pure arithmetic — refined count `H ≤ C(s,2) + r·s + p` and gate bound
  `H + s ≤ tot − nc` give `(nr−r−q) + √(2(nr−p−q)+(r−1/2)²) + 1/2 ≤ tot − nc`.
* `refined_lemma1_binary`, `refined_lemma1`: the counting → numeric bound on `{∨}`-circuits.
* `count_of_opPair`: the existing operand-pair count `H ≤ C(β,2)` rewritten (via
  `C(b0+b1,2) = C(b1,2) + b0·b1 + C(b0,2)`) into the refined form `r = |B0|`, `p = C(|B0|,2)`.

## End-to-end

* `hmat_of_hrefined`: refined bound on `Aᵀ` + transposition + extraction → matrix arm;
* `theorem2_ii_v2`: matrix arm + Yao bound → target (transposition route);
* `theorem2_ii_unconditional`: the full statement, with **no hypotheses**.
-/ 

set_option linter.unusedTactic false


namespace ThreshMon

theorem refined_lemma1_arith (nr nc q p r s tot : ℕ)
    (hq : q ≤ nr) (hp : p ≤ nr - q) (hr : 1 ≤ r)
    (hcount : nr - q ≤ s.choose 2 + r * s + p)
    (hgate : nr - q + s ≤ tot - nc) :
    (nr - r - q : ℝ) + Real.sqrt (2 * ((nr - p - q : ℕ):ℝ) + ((r:ℝ) - 1/2)^2) + 1/2
      ≤ ((tot - nc : ℕ) : ℝ) := by
  set H : ℕ := nr - q with hH
  have hp' : p ≤ H := hp
  have hHs : H ≤ s.choose 2 + r * s + p := hcount
  have hchoose : (s.choose 2 : ℕ) = s * (s - 1) / 2 := Nat.choose_two_right s
  have hrhs : s*s + (2*r-1)*s = s*(s-1) + 2*(r*s) := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs
    · subst hs0; simp
    · apply Nat.cast_injective (R := ℤ)
      have h2r : ((2*r-1:ℕ):ℤ) = 2*(r:ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2*r), Nat.cast_mul, Nat.cast_one]; push_cast; ring
      have h2s : ((s-1:ℕ):ℤ) = (s:ℤ) - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
      push_cast
      rw [h2r, h2s]; ring
  have hkey : 2 * (H - p) ≤ s * s + (2*r - 1) * s := by
    rw [hchoose] at hHs
    have h2 : (s*(s-1)/2)*2 ≤ s*(s-1) := Nat.div_mul_le_self _ _
    have h2H : 2*(H-p) = 2*H - 2*p := by omega
    have : 2*H ≤ s*(s-1) + 2*(r*s) + 2*p := by omega
    have : 2*H - 2*p ≤ s*(s-1) + 2*(r*s) := by omega
    rw [hrhs]
    omega
  have hsqrt : Real.sqrt (2 * ((H - p : ℕ):ℝ) + ((r:ℝ) - 1/2)^2) ≤ (s:ℝ) + (r:ℝ) - 1/2 := by
    have hcast : 2 * ((H - p : ℕ):ℝ) + ((r:ℝ) - 1/2)^2 ≤ ((s:ℝ) + (r:ℝ) - 1/2)^2 := by
      have hkeyR : 2 * ((H - p : ℕ):ℝ) ≤ (s:ℝ)*(s:ℝ) + (2*(r:ℝ) - 1)*(s:ℝ) := by
        have := hkey
        have hcast2 : ((2*(H-p) : ℕ):ℝ) ≤ ((s*s + (2*r-1)*s : ℕ):ℝ) := by exact_mod_cast hkey
        have hr1 : ((2*r-1:ℕ):ℝ) = 2*(r:ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2*r), Nat.cast_mul, Nat.cast_one]; push_cast; ring
        push_cast at hcast2
        rw [hr1] at hcast2
        linarith
      nlinarith [hkeyR]
    rw [show (s:ℝ) + (r:ℝ) - 1/2 = Real.sqrt (((s:ℝ)+(r:ℝ)-1/2)^2) from
      (Real.sqrt_sq (by
        have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
        have : (0:ℝ) ≤ (s:ℝ) := Nat.cast_nonneg s
        linarith)).symm]
    exact Real.sqrt_le_sqrt hcast
  have hpq : (nr - p - q) = (H - p) := by
    rw [hH]
    omega
  rw [hpq]
  have hgateR : (H:ℝ) + (s:ℝ) ≤ ((tot - nc : ℕ):ℝ) := by
    have : ((H + s : ℕ):ℝ) ≤ ((tot - nc : ℕ):ℝ) := by exact_mod_cast hgate
    push_cast at this; linarith
  have hnrq : (nr:ℝ) - (r:ℝ) - (q:ℝ) = (H:ℝ) - (r:ℝ) := by
    have hHq : (H:ℝ) = (nr:ℝ) - (q:ℝ) := by
      rw [hH, Nat.cast_sub hq]
    rw [hHq]; ring
  rw [hnrq]
  nlinarith [hsqrt, hgateR]

end ThreshMon

/-! ### Monotonicity of the refined bound in `(q, r, p)` and the bridge to `hrefined` -/

namespace ThreshMon

/-- `g(r,A) = -r + √(2A + (r-½)²)` is monotone increasing in `A`. -/
lemma g_mono_A {A A' : ℝ} (r : ℝ) (hA : A ≤ A') :
    -r + Real.sqrt (2*A + (r - 1/2)^2) ≤ -r + Real.sqrt (2*A' + (r - 1/2)^2) := by
  have h1 : 2*A + (r-1/2)^2 ≤ 2*A' + (r-1/2)^2 := by linarith
  linarith [Real.sqrt_le_sqrt h1]

/-- `g(r,A)` is monotone decreasing in `r` (for `r ≥ 1`, `A ≥ 0`). -/
lemma g_antitone_r {A r r' : ℝ} (hA : 0 ≤ A) (hr : r ≤ r') (hr1 : 1 ≤ r) :
    -r' + Real.sqrt (2*A + (r' - 1/2)^2) ≤ -r + Real.sqrt (2*A + (r - 1/2)^2) := by
  set s := Real.sqrt (2*A + (r - 1/2)^2) with hs
  set s' := Real.sqrt (2*A + (r' - 1/2)^2) with hs'
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs'0 : 0 ≤ s' := Real.sqrt_nonneg _
  have hs2 : s^2 = 2*A + (r-1/2)^2 := Real.sq_sqrt (by nlinarith)
  have hs'2 : s'^2 = 2*A + (r'-1/2)^2 := Real.sq_sqrt (by nlinarith)
  have hr12 : (0:ℝ) < r - 1/2 := by linarith
  -- key: (r-1/2) ≤ s
  have hkey : r - 1/2 ≤ s := by
    have hsq : (r-1/2)^2 ≤ s^2 := by rw [hs2]; nlinarith
    nlinarith [sq_nonneg (s - (r-1/2)), sq_nonneg (s + (r-1/2)), hs0, hr12, hsq]
  -- suffices s' ≤ s + (r'-r)
  suffices hsuff : s' ≤ s + (r' - r) by linarith
  have hd : 0 ≤ r' - r := by linarith
  have hstep : s'^2 ≤ (s + (r' - r))^2 := by
    rw [hs'2]
    nlinarith [hs2, hkey, hd, mul_nonneg hd (by linarith : (0:ℝ) ≤ s - (r-1/2))]
  calc s' = Real.sqrt (s'^2) := (Real.sqrt_sq hs'0).symm
    _ ≤ Real.sqrt ((s + (r'-r))^2) := Real.sqrt_le_sqrt hstep
    _ = s + (r'-r) := Real.sqrt_sq (by linarith)

/-- Arithmetic bridge: under `q ≤ 1`, `r ≤ L`, `p ≤ 2L − q` (and `2L < n`), the refined
Lemma-1 radicand-at-`(q,r,p)` dominates the `hrefined` target. -/
theorem refined_ge_target (n L q p r : ℕ) (hn : 2 ≤ n) (hLt : 2 * L < n)
    (hq1 : q ≤ 1) (hr1 : 1 ≤ r) (hrL : r ≤ L) (hpq : p ≤ 2 * L - q)
    (hqn : q ≤ n) (hpn : p ≤ n - q) (hrqn : r + q ≤ n) :
    ((n - L - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((n - 2*L : ℕ):ℝ) + ((L:ℝ) - 1/2)^2) + 1/2
      ≤ ((n - r - q : ℕ) : ℝ) + Real.sqrt (2 * ((n - p - q : ℕ):ℝ) + ((r:ℝ) - 1/2)^2) + 1/2 := by
  have h2L : 2 * L ≤ n := by omega
  -- cast rewrites
  have e1 : ((n - r - q : ℕ):ℝ) = (n:ℝ) - (r:ℝ) - (q:ℝ) := by
    rw [Nat.cast_sub (by omega : q ≤ n - r), Nat.cast_sub (by omega : r ≤ n)]
  have e1' : ((n - L - 1 : ℕ):ℝ) = (n:ℝ) - (L:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - L), Nat.cast_sub (by omega : L ≤ n)]
    push_cast; ring
  have e2 : ((n - p - q : ℕ):ℝ) = (n:ℝ) - (p:ℝ) - (q:ℝ) := by
    rw [Nat.cast_sub (by omega : q ≤ n - p), Nat.cast_sub (by omega : p ≤ n)]
  have e2' : ((n - 2*L : ℕ):ℝ) = (n:ℝ) - 2*(L:ℝ) := by
    rw [Nat.cast_sub h2L]; push_cast; ring
  rw [e1, e1', e2, e2']
  -- reduce to: (n-L-1) + sqrt(2(n-2L)+(L-.5)^2) ≤ (n-r-q)+sqrt(2(n-p-q)+(r-.5)^2)
  -- M = n - q - L (target) vs actual: use g-form
  -- A* = n - 2L ; A_actual = n - p - q ; have A* ≤ A_actual
  have hAle : (n:ℝ) - 2*(L:ℝ) ≤ (n:ℝ) - (p:ℝ) - (q:ℝ) := by
    have : (p:ℝ) + (q:ℝ) ≤ 2*(L:ℝ) := by
      have : p + q ≤ 2 * L := by omega
      exact_mod_cast this
    linarith
  have hA0 : (0:ℝ) ≤ (n:ℝ) - 2*(L:ℝ) := by
    have : (2*L:ℝ) ≤ (n:ℝ) := by exact_mod_cast h2L
    linarith
  have hrR : (r:ℝ) ≤ (L:ℝ) := by exact_mod_cast hrL
  have hr1R : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr1
  -- g(r, A_actual) ≥ g(L, A*)
  have hg1 : -(r:ℝ) + Real.sqrt (2*((n:ℝ)-(p:ℝ)-(q:ℝ)) + ((r:ℝ)-1/2)^2)
      ≥ -(r:ℝ) + Real.sqrt (2*((n:ℝ)-2*(L:ℝ)) + ((r:ℝ)-1/2)^2) := by
    have := g_mono_A (r:ℝ) hAle
    linarith
  have hg2 : -(r:ℝ) + Real.sqrt (2*((n:ℝ)-2*(L:ℝ)) + ((r:ℝ)-1/2)^2)
      ≥ -(L:ℝ) + Real.sqrt (2*((n:ℝ)-2*(L:ℝ)) + ((L:ℝ)-1/2)^2) := by
    have := g_antitone_r (A := (n:ℝ)-2*(L:ℝ)) hA0 hrR hr1R
    linarith
  have hqR : (q:ℝ) ≤ 1 := by exact_mod_cast hq1
  -- hg1, hg2 rewritten as `g(L, A*) ≤ g(r, A_p)`:
  --   -L + sqrt(2(n-2L)+(L-½)²) ≤ -r + sqrt(2(n-p-q)+(r-½)²)
  linarith [hg1, hg2, hqR]

/-- Part (vi) pointwise core. -/
theorem part6_pointwise (n : ℕ) (hn : 2 ≤ n) (L : ℝ) (hL0 : 0 ≤ L) (hL : 2*L < (n:ℝ)) :
    2*(n:ℝ) + Real.sqrt (2*(n:ℝ) - 4)/3 - 19/6 ≤
      max (2*(n:ℝ) + L - 4) (2*(n:ℝ) - L - 3/2 + Real.sqrt (2*(n:ℝ) + L^2 - 5*L + 1/4)) := by
  set nr : ℝ := (n:ℝ) with hnrdef
  set r : ℝ := Real.sqrt (2*nr - 4) with hrdef
  have hnr2 : nr = (n:ℝ) := hnrdef
  have h2n : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hn4 : (4:ℝ) ≤ 2*nr := by rw [hnrdef]; linarith
  have hr2 : r^2 = 2*nr - 4 := by rw [hrdef]; exact Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set T : ℝ := r/3 + 5/6 with hTdef
  set tgt : ℝ := 2*nr + r/3 - 19/6 with htgtdef
  have hf1T : 2*nr + T - 4 = tgt := by rw [hTdef, htgtdef]; ring
  by_cases hcase : T ≤ L
  · apply le_max_of_le_left
    rw [← hf1T]; linarith
  · push Not at hcase
    apply le_max_of_le_right
    set A : ℝ := 2*nr + L^2 - 5*L + 1/4 with hAdef
    set B : ℝ := L + r/3 - 5/3 with hBdef
    have hA0 : 0 ≤ A := by rw [hAdef]; nlinarith [sq_nonneg (L - 5/2), hr2, hr0]
    have hB2 : B^2 ≤ A := by
      have hTL : T - L ≥ 0 := by linarith
      have hTval : T = r/3 + 5/6 := hTdef
      rw [hAdef, hBdef]
      nlinarith [hr2, hTL, hTval, hr0,
        mul_nonneg hTL (by linarith : (0:ℝ) ≤ 5/3 + 2*r/3)]
    have hsqrtB : B ≤ Real.sqrt A := by
      calc B ≤ |B| := le_abs_self B
        _ = Real.sqrt (B^2) := (Real.sqrt_sq_eq_abs B).symm
        _ ≤ Real.sqrt A := Real.sqrt_le_sqrt hB2
    have hfinal : tgt ≤ 2*nr - L - 3/2 + Real.sqrt A := by
      have hb : 2*nr - L - 3/2 + B = tgt := by rw [hBdef, htgtdef]; ring
      linarith [hsqrtB]
    exact hfinal

/-- In the regime `2·AND ≥ n`, the elementary bound `2n−4+AND` already dominates the target. -/
theorem twoL_ge_case (n : ℕ) (hn : 2 ≤ n) (sz ORAND AND : ℕ)
    (hORr : (2:ℝ)*(n:ℝ) - 4 ≤ (ORAND:ℝ))
    (hszeq : (sz:ℝ) = (ORAND:ℝ) + (AND:ℝ))
    (hge : n ≤ 2 * AND) :
    2*(n:ℝ) + Real.sqrt (2*(n:ℝ) - 4)/3 - 19/6 ≤ (sz:ℝ) := by
  have hANDhalf : (n:ℝ)/2 ≤ (AND:ℝ) := by
    have hh : (n:ℝ) ≤ 2*(AND:ℝ) := by exact_mod_cast hge
    linarith
  rcases Nat.lt_or_ge n 5 with hsmall | hbig
  · interval_cases n
    · have hge2 : (1:ℝ) ≤ (AND:ℝ) := by
        have hh : (2:ℝ) ≤ 2*(AND:ℝ) := by exact_mod_cast hge
        linarith
      have hs0 : Real.sqrt (2*2 - 4) = 0 := by
        have h : (2*2 - 4 : ℝ) = 0 := by norm_num
        rw [h, Real.sqrt_zero]
      have htgt : 2*(2:ℝ) + Real.sqrt (2*(2:ℝ) - 4)/3 - 19/6 ≤ 5/6 := by
        push_cast; rw [hs0]; norm_num
      push_cast at hORr hge2 ⊢; nlinarith [hORr, hszeq, hge2, htgt]
    · have hge2 : (3:ℝ)/2 ≤ (AND:ℝ) := by
        have hh : (3:ℝ) ≤ 2*(AND:ℝ) := by exact_mod_cast hge
        linarith
      push_cast
      have hsq : Real.sqrt (2*3 - 4) ≤ 1.415 := by
        rw [show (1.415:ℝ) = Real.sqrt ((1.415:ℝ)^2) from (Real.sqrt_sq (by norm_num)).symm]
        apply Real.sqrt_le_sqrt; norm_num
      have hgoal : 2*(3:ℝ) + Real.sqrt (2*(3:ℝ) - 4)/3 - 19/6 ≤ 3.31 := by
        push_cast; nlinarith [hsq]
      push_cast at hORr hge2 ⊢; nlinarith [hORr, hszeq, hge2, hgoal]
    · have hge2 : (2:ℝ) ≤ (AND:ℝ) := by
        have hh : (4:ℝ) ≤ 2*(AND:ℝ) := by exact_mod_cast hge
        linarith
      push_cast
      have hsq : Real.sqrt (2*4 - 4) ≤ 2 := by
        rw [show (2:ℝ) = Real.sqrt ((2:ℝ)^2) from (Real.sqrt_sq (by norm_num)).symm]
        apply Real.sqrt_le_sqrt; norm_num
      have hgoal : 2*(4:ℝ) + Real.sqrt (2*(4:ℝ) - 4)/3 - 19/6 ≤ 11/2 := by
        push_cast; nlinarith [hsq]
      push_cast at hORr hge2 ⊢; nlinarith [hORr, hszeq, hge2, hgoal]
  · have h5 : (5:ℝ) ≤ (n:ℝ) := by exact_mod_cast hbig
    have hsqn : Real.sqrt (2*(n:ℝ) - 4) ≤ (n:ℝ) := by
      have h2 : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      have hnn : (2*(n:ℝ)-4) ≤ (n:ℝ)*(n:ℝ) := by nlinarith [h2]
      calc Real.sqrt (2*(n:ℝ)-4) ≤ Real.sqrt ((n:ℝ)*(n:ℝ)) := Real.sqrt_le_sqrt hnn
        _ = (n:ℝ) := Real.sqrt_mul_self (by positivity)
    nlinarith [hORr, hszeq, hANDhalf, hsqn, h5]

/-- **Arithmetic assembly of Theorem 2(ii)** (part vi). -/
theorem theorem2_ii_arith (n : ℕ) (hn : 2 ≤ n) (sz ORAND AND : ℕ)
    (hOR : 2*n - 4 ≤ ORAND)
    (hsum : sz = ORAND + AND)
    (hmat : 2*AND < n →
      2*(n:ℝ) - (AND:ℝ) - 3/2 + Real.sqrt (2*(n:ℝ) + (AND:ℝ)^2 - 5*(AND:ℝ) + 1/4) ≤ (sz:ℝ)) :
    2*(n:ℝ) + Real.sqrt (2*(n:ℝ) - 4)/3 - 19/6 ≤ (sz:ℝ) := by
  have h2n : ((2*n - 4 : ℕ):ℝ) = 2*(n:ℝ) - 4 := by
    have : 4 ≤ 2*n := by omega
    push_cast [this]; ring
  have hORr : (2:ℝ)*(n:ℝ) - 4 ≤ (ORAND:ℝ) := by
    have h' : ((2*n-4:ℕ):ℝ) ≤ (ORAND:ℝ) := by exact_mod_cast hOR
    rw [h2n] at h'; exact h'
  have hszeq : (sz:ℝ) = (ORAND:ℝ) + (AND:ℝ) := by rw [hsum]; push_cast; ring
  rcases lt_or_ge (2*AND) n with hlt | hge
  · have hmat' := hmat hlt
    have hsz1 : 2*(n:ℝ) + (AND:ℝ) - 4 ≤ (sz:ℝ) := by nlinarith [hORr, hszeq]
    have hLr : 2*(AND:ℝ) < (n:ℝ) := by exact_mod_cast hlt
    have hAND0 : (0:ℝ) ≤ (AND:ℝ) := by positivity
    have hmm := part6_pointwise n hn (AND:ℝ) hAND0 hLr
    have hmaxle : max (2*(n:ℝ) + (AND:ℝ) - 4)
        (2*(n:ℝ) - (AND:ℝ) - 3/2 + Real.sqrt (2*(n:ℝ) + (AND:ℝ)^2 - 5*(AND:ℝ) + 1/4)) ≤ (sz:ℝ) :=
      max_le hsz1 hmat'
    linarith [hmm, hmaxle]
  · exact twoL_ge_case n hn sz ORAND AND hORr hszeq hge

end ThreshMon


/-! ### Refined Lemma 1 (binary form): the counting hypothesis ↦ numeric bound -/


open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting

variable {nc nr : ℕ}

/-- **Refined Lemma 1 (binary form).**  For a binary `{∨}`-circuit `C` computing a Boolean matrix
`A` with no zero columns and pairwise incomparable rows, and with `q` = number of weight-1 rows,
`p` a parameter (number of weight-2 rows), `r ≥ 1` (row-family count), **given** the refined
combinatorial count `#heavy ≤ C(|B1|,2) + r·|B1| + p` (where `|B1|` is the number of operand
supports of weight ≥ 2), the OR-gate count obeys
`(nr − r − q) + √(2(nr − p − q) + (r − 1/2)²) + 1/2 ≤ C⁺(C)`.

This is the second assertion of Lemma 1 in the paper, with the counting hypothesis factored out. -/
theorem refined_lemma1_binary {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    (q p r : ℕ) (hq : q = (lightRows A).card) (hpq : p ≤ nr - q) (hr1 : 1 ≤ r)
    (hrq : r + q ≤ nr) (hnr2 : 2 ≤ nr)
    (hcount : (heavyRows A).card ≤ (B1 hbin hρ).card.choose 2
        + r * (B1 hbin hρ).card + p) :
    ((nr - r - q : ℕ) : ℝ) + Real.sqrt (2 * ((nr - p - q : ℕ):ℝ) + ((r:ℝ) - 1/2)^2) + 1/2
      ≤ (C.complexity : ℝ) := by
  classical
  -- H + q = nr, with H = heavyRows card
  have hnr1 : 1 < nr := by omega
  have hHL : (heavyRows A).card + (lightRows A).card = nr :=
    heavy_add_light (fun i => no_zero_row hinc hnr1 i)
  -- gate count
  have hgate : (heavyRows A).card + (B1 hbin hρ).card ≤ C.N - nc :=
    heavy_add_B1_le_gates hinc hbin hρ
  have hcomplex : C.complexity = C.N - nc := rfl
  -- rewrite q = lightRows card
  have hcount' : (heavyRows A).card ≤ (B1 hbin hρ).card.choose 2 + r * (B1 hbin hρ).card + p :=
    hcount
  -- apply arith with s = B1.card, tot = C.N
  have hHq : nr - q = (heavyRows A).card := by rw [hq]; omega
  have hmain := refined_lemma1_arith nr nc q p r (B1 hbin hρ).card C.N
    (by omega) hpq hr1 (by rw [hHq]; exact hcount') (by rw [hHq]; exact hgate)
  rw [hcomplex]
  -- hmain has ↑nr - ↑r - ↑q ; goal has ↑(nr - r - q).  Need r + q ≤ nr.
  have hcast : (nr - r - q : ℕ) = nr - (r + q) := by omega
  rw [hcast, Nat.cast_sub hrq]
  push_cast
  linarith [hmain]

end Counting
end Circuit
end Lin
end ThreshMon

open Cslib.Circuits
namespace ThreshMon

/-- **Theorem 2(ii), paragraph-ii-style reduction.**  Every `{∧,∨}`-circuit `c` computing `T_n^2`
(`n ≥ 2`) has size at least `2n + √(2n−4)/3 − 19/6`, assuming the two a-priori inputs of the
proof of parts iii)–vi):

* `horBound`: Yao's universal bound `2n − 4 ≤ #OR`;
* `hmatrix2`: the **refined** OR-matrix extraction — when `2L < n` (with `L` the AND-count), there is
  a Boolean matrix `A` of `mm ≤ 2L` rows, no zero row, no zero column, pairwise incomparable rows of
  `Aᵀ`, and whose linear complexity plus `L` fits in `c.size`; moreover the number of its weight-2
  rows `p`, weight-1 rows `q ≤ 1`, and the row-family count `r ≤ L` control the refined count
  `mm − q ≤ C(|B1|,2) + r·|B1| + p`.  Rather than restate the full combinatorial detail, we take the
  already-reduced numeric consequence as hypothesis (`hmat2`): the bound
  `2n − L − 3/2 + √(2n + L² − 5L + 1/4) ≤ c.size`. -/
theorem theorem2_ii (n : ℕ) (hn : 2 ≤ n)
    (horBound : ∀ c : Circuit n 1, c.Computes interp (single (threshold n 2)) →
      2 * n - 4 ≤ circuitOpCount isOr c)
    (hmat2 : ∀ c : Circuit n 1, c.Computes interp (single (threshold n 2)) →
      circuitOpCount isAnd c * 2 < n →
      2*(n:ℝ) - (circuitOpCount isAnd c:ℝ) - 3/2
        + Real.sqrt (2*(n:ℝ) + (circuitOpCount isAnd c:ℝ)^2 - 5*(circuitOpCount isAnd c:ℝ) + 1/4)
        ≤ (c.size:ℝ))
    (c : Circuit n 1) (hc : c.Computes interp (single (threshold n 2))) :
    2*(n:ℝ) + Real.sqrt (2*(n:ℝ) - 4)/3 - 19/6 ≤ (c.size:ℝ) := by
  set O := circuitOpCount isOr c with hO
  set L := circuitOpCount isAnd c with hL
  have hOR : 2*n - 4 ≤ O := by rw [hO]; exact horBound c hc
  have hsum : c.size = O + L := by rw [hO, hL]; have h := size_eq_and_add_or c; omega
  have hmat : 2*L < n → 2*(n:ℝ) - (L:ℝ) - 3/2
        + Real.sqrt (2*(n:ℝ) + (L:ℝ)^2 - 5*(L:ℝ) + 1/4) ≤ (c.size:ℝ) := by
    intro hlt
    have hlt' : circuitOpCount isAnd c * 2 < n := by rw [← hL]; omega
    have := hmat2 c hc hlt'
    rwa [← hL] at this
  exact theorem2_ii_arith n hn c.size O L hOR hsum hmat

end ThreshMon

/-! ### Refined Lemma 1 (matrix form) -/

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
variable {nc nr : ℕ}

/-- **Refined Lemma 1 (matrix form).**  Packaging of `refined_lemma1_binary` through the minimal
binary `{∨}`-circuit.  The refined counting hypothesis `hcount` is stated about `binar C0`'s operand
supports `B1`. -/
theorem refined_lemma1 {A : BMat nr nc} (hinc : RowsIncomparable A)
    (hcol : ∀ j : Fin nc, ∃ i : Fin nr, A i j = true)
    (hnr2 : 2 ≤ nr)
    (q p r : ℕ)
    (hq : q = (lightRows A).card) (hpq : p ≤ nr - q) (hr1 : 1 ≤ r) (hrq : r + q ≤ nr)
    (C0 : Circuit nc) (hC0 : C0.equivComplexity = linComplexity A) (h0comp : Computes C0 A)
    (hcount : ∀ (ρ : Fin nr → Fin (C0.binar).N) (hρ : ∀ i, (C0.binar).repr (ρ i) = A i),
      (heavyRows A).card ≤
        (Counting.B1 (binar_isBinary C0) hρ).card.choose 2
        + r * (Counting.B1 (binar_isBinary C0) hρ).card + p) :
    ((nr - r - q : ℕ) : ℝ) + Real.sqrt (2 * ((nr - p - q : ℕ):ℝ) + ((r:ℝ) - 1/2)^2) + 1/2
      ≤ (linComplexity A : ℝ) := by
  classical
  have hbinc : Computes (C0.binar) A := binar_computes C0 A h0comp
  obtain ⟨ρ, hρ⟩ := exists_repr_of_computes (C0.binar) A hbinc
  have hbinb := Counting.refined_lemma1_binary hinc (binar_isBinary C0) hρ q p r hq hpq hr1 hrq hnr2
    (hcount ρ hρ)
  rw [binar_complexity] at hbinb
  rw [← hC0]
  exact hbinb

/-! ### Paper step (vi): the full numeric endgame from `q ≤ 1`, `r ≤ L`, `p ≤ 2L − q` -/

/-- **Paper step (vi), full numeric endgame.**  Let `A` be the matrix `Aᵀ` of the `∧`-argument sums
(`nr = n` variables as rows, `nc = mm ≤ 2L` slots as columns), with no zero column and pairwise
incomparable rows.  Given the paragraph-(iv)/(v) conclusions `q ≤ 1` (weight-`1` rows),
`p ≤ 2L − q` (weight-`2` rows) and `r ≤ L` (family bound), plus the refined counting hypothesis
`H ≤ C(|B1|,2) + r·|B1| + p` and the gate bound, the `hrefined` target
`(n − L − 1) + √(2(n−2L) + (L−½)²) + ½ ≤ C⁺(A)` holds. -/
theorem refined_endgame {A : BMat nr nc} (hinc : RowsIncomparable A)
    (hcol : ∀ j : Fin nc, ∃ i : Fin nr, A i j = true)
    (hnr2 : 2 ≤ nr) (hnr : nc < nr)
    (L q p r : ℕ) (h2L : nc ≤ 2 * L) (hLt : 2 * L < nr)
    (hq1 : q ≤ 1) (hr1 : 1 ≤ r) (hrL : r ≤ L) (hpq : p ≤ 2 * L - q)
    (hq : q = (lightRows A).card)
    (hpq' : p ≤ nr - q) (hrq : r + q ≤ nr)
    (C0 : Circuit nc) (hC0 : C0.equivComplexity = linComplexity A) (h0comp : Computes C0 A)
    (hcount : ∀ (ρ : Fin nr → Fin (C0.binar).N) (hρ : ∀ i, (C0.binar).repr (ρ i) = A i),
      (heavyRows A).card ≤
        (Counting.B1 (binar_isBinary C0) hρ).card.choose 2
        + r * (Counting.B1 (binar_isBinary C0) hρ).card + p) :
    ((nr - L - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((nr - 2*L : ℕ):ℝ) + ((L:ℝ) - 1/2)^2) + 1/2
      ≤ (linComplexity A : ℝ) := by
  have hq_le_n : q ≤ nr := by omega
  have hlow := refined_lemma1 hinc hcol hnr2 q p r hq hpq' hr1 hrq C0 hC0 h0comp hcount
  have hbridge := refined_ge_target nr L q p r hnr2 hLt hq1 hr1 hrL hpq hq_le_n hpq' hrq
  linarith [hlow, hbridge]

/-! ### `hrefined` from the paper's explicit paragraph-(iv)/(v) data on `Aᵀ` -/

/-- **`hrefined` from the paper's paragraph-(iv)/(v) data.**  For the extraction matrix `Aᵀ : BMat n mm`
(rows = variables, columns = the `mm ≤ 2L` kept `∧`-argument slots), suppose we are given the paper's
concrete conclusions on `Aᵀ`:

* `q ≤ 1` weight-`1` rows, `p ≤ 2L − q` weight-`2` rows, `r ≤ L` (family bound), with `q`, `p`, `r`
  the actual counts of `Aᵀ`;
* a minimal `{∨}`-circuit `C0` (`equivComplexity = linComplexity Aᵀ`) whose `binar` satisfies the
  refined counting hypothesis `H ≤ C(|B1|,2) + r·|B1| + p`.

Then the `hrefined` numeric lower bound on `linComplexity Aᵀ` holds. -/
theorem hrefined_of_slotdata
    (A : BMat nr nc) (hinc : RowsIncomparable A) (hcol : ∀ j : Fin nc, ∃ i : Fin nr, A i j = true)
    (hnr2 : 2 ≤ nr) (hnr : nc < nr)
    (L q p r : ℕ) (h2L : nc ≤ 2 * L) (hLt : 2 * L < nr)
    (hq1 : q ≤ 1) (hr1 : 1 ≤ r) (hrL : r ≤ L) (hpq : p ≤ 2 * L - q)
    (hq : q = (lightRows A).card) (hpq' : p ≤ nr - q) (hrq : r + q ≤ nr)
    (C0 : Circuit nc) (hC0 : C0.equivComplexity = linComplexity A) (h0comp : Computes C0 A)
    (hcount : ∀ (ρ : Fin nr → Fin (C0.binar).N) (hρ : ∀ i, (C0.binar).repr (ρ i) = A i),
      (heavyRows A).card ≤
        (Counting.B1 (binar_isBinary C0) hρ).card.choose 2
        + r * (Counting.B1 (binar_isBinary C0) hρ).card + p) :
    ((nr - L - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((nr - 2*L : ℕ):ℝ) + ((L:ℝ) - 1/2)^2) + 1/2
      ≤ (linComplexity A : ℝ) :=
  refined_endgame hinc hcol hnr2 hnr L q p r h2L hLt hq1 hr1 hrL hpq hq hpq' hrq C0 hC0 h0comp hcount

end Circuit
end Lin
end ThreshMon

/-! ### Arithmetic assembly via transposition (parts iv–vi, avoiding part iii) -/

namespace ThreshMon

theorem part6_pointwise2 (n : ℕ) (hn : 2 ≤ n) (L : ℝ) (hL0 : 0 ≤ L) (hL : 2*L < (n:ℝ)) :
    2*(n:ℝ) + Real.sqrt (2*(n:ℝ) - 4)/3 - 19/6 ≤
      max (2*(n:ℝ) + L - 4) (2*(n:ℝ) - 2*L - 1/2 + Real.sqrt (2*((n:ℝ) - 2*L) + (L - 1/2)^2)) := by
  set nr : ℝ := (n:ℝ) with hnrdef
  set r : ℝ := Real.sqrt (2*nr - 4) with hrdef
  have h2n : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hn4 : (4:ℝ) ≤ 2*nr := by rw [hnrdef]; linarith
  have hr2 : r^2 = 2*nr - 4 := by rw [hrdef]; exact Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set T : ℝ := r/3 + 5/6 with hTdef
  set tgt : ℝ := 2*nr + r/3 - 19/6 with htgtdef
  have hf1T : 2*nr + T - 4 = tgt := by rw [hTdef, htgtdef]; ring
  by_cases hcase : T ≤ L
  · apply le_max_of_le_left; rw [← hf1T]; linarith
  · push Not at hcase
    apply le_max_of_le_right
    set A : ℝ := 2*(nr - 2*L) + (L - 1/2)^2 with hAdef
    set Bv : ℝ := 2*L + r/3 - 8/3 with hBdef
    have hA0 : 0 ≤ A := by rw [hAdef]; nlinarith [sq_nonneg (L-1/2), hL]
    by_cases hB : Bv ≤ 0
    · have : Bv ≤ Real.sqrt A := le_trans hB (Real.sqrt_nonneg A)
      have hb : 2*nr - 2*L - 1/2 + Bv = tgt := by rw [hBdef, htgtdef]; ring
      linarith [this, hb]
    · push Not at hB
      have hB2 : Bv^2 ≤ A := by
        have hTL : T - L ≥ 0 := by linarith
        have hTval : T = r/3 + 5/6 := hTdef
        have hLB : 2*L + r/3 - 8/3 > 0 := hB
        rw [hAdef, hBdef]
        nlinarith [hr2, hTL, hTval, hr0, sq_nonneg (T - L), sq_nonneg (L - 1/2),
                   sq_nonneg (r - 1), sq_nonneg (r - 4), mul_nonneg hTL (le_of_lt hLB)]
      have hsqrtB : Bv ≤ Real.sqrt A := by
        calc Bv ≤ |Bv| := le_abs_self Bv
          _ = Real.sqrt (Bv^2) := (Real.sqrt_sq_eq_abs Bv).symm
          _ ≤ Real.sqrt A := Real.sqrt_le_sqrt hB2
      have hb : 2*nr - 2*L - 1/2 + Bv = tgt := by rw [hBdef, htgtdef]; ring
      linarith [hsqrtB, hb]

/-- In the regime `2·AND ≥ n`, the elementary bound `2n−4+AND` dominates the target. -/
theorem twoL_ge_case2 (n : ℕ) (hn : 2 ≤ n) (sz ORAND AND : ℕ)
    (hORr : (2:ℝ)*(n:ℝ) - 4 ≤ (ORAND:ℝ)) (hszeq : (sz:ℝ) = (ORAND:ℝ) + (AND:ℝ))
    (hge : n ≤ 2 * AND) :
    2*(n:ℝ) + Real.sqrt (2*(n:ℝ) - 4)/3 - 19/6 ≤ (sz:ℝ) := by
  have hANDhalf : (n:ℝ)/2 ≤ (AND:ℝ) := by
    have hh : (n:ℝ) ≤ 2*(AND:ℝ) := by exact_mod_cast hge
    linarith
  -- sqrt(2n-4) <= n  for n>=2
  have hsqn : Real.sqrt (2*(n:ℝ) - 4) ≤ (n:ℝ) := by
    have h2 : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hnn : (2*(n:ℝ)-4) ≤ (n:ℝ)*(n:ℝ) := by nlinarith [h2]
    calc Real.sqrt (2*(n:ℝ)-4) ≤ Real.sqrt ((n:ℝ)*(n:ℝ)) := Real.sqrt_le_sqrt hnn
      _ = (n:ℝ) := Real.sqrt_mul_self (by positivity)
  rcases Nat.lt_or_ge n 5 with hsmall | hbig
  · -- n ∈ {2,3,4}: handle with interval_cases and explicit numeric target
    interval_cases n
    · -- n=2: target = 5/6; sz >= 0 + AND >= 1 (since 2 <= 2*AND)
      have hge2 : (1:ℝ) ≤ (AND:ℝ) := by
        have hh : (2:ℝ) ≤ 2*(AND:ℝ) := by exact_mod_cast hge
        linarith
      have hgoal : 2*(2:ℝ) + Real.sqrt (2*(2:ℝ) - 4)/3 - 19/6 ≤ 5/6 := by
        have hs0 : Real.sqrt (2*(2:ℝ) - 4) = 0 := by
          have h : (2*(2:ℝ) - 4 : ℝ) = 0 := by norm_num
          rw [h, Real.sqrt_zero]
        rw [hs0]; norm_num
      have hORrr : (0:ℝ) ≤ (ORAND:ℝ) := by positivity
      linarith [hORrr, hszeq, hge2, hgoal]
    · -- n=3: target 3.304; sz >= 2 + 1.5 = 3.5
      have hge2 : (3:ℝ)/2 ≤ (AND:ℝ) := by
        have hh : (3:ℝ) ≤ 2*(AND:ℝ) := by exact_mod_cast hge
        linarith
      have hgoal : 2*(3:ℝ) + Real.sqrt (2*(3:ℝ) - 4)/3 - 19/6 ≤ 3.31 := by
        have hsq : Real.sqrt (2*(3:ℝ) - 4) ≤ 1.415 := by
          rw [show (1.415:ℝ) = Real.sqrt ((1.415:ℝ)^2) from (Real.sqrt_sq (by norm_num)).symm]
          apply Real.sqrt_le_sqrt; norm_num
        nlinarith [hsq]
      have hORrr : (2:ℝ) ≤ (ORAND:ℝ) := by push_cast at hORr; linarith
      linarith [hORrr, hszeq, hge2, hgoal]
    · -- n=4: target 5.5; sz >= 4 + 2 = 6
      have hge2 : (2:ℝ) ≤ (AND:ℝ) := by
        have hh : (4:ℝ) ≤ 2*(AND:ℝ) := by exact_mod_cast hge
        linarith
      have hgoal : 2*(4:ℝ) + Real.sqrt (2*(4:ℝ) - 4)/3 - 19/6 ≤ 11/2 := by
        have hsq : Real.sqrt (2*(4:ℝ) - 4) ≤ 2 := by
          rw [show (2:ℝ) = Real.sqrt ((2:ℝ)^2) from (Real.sqrt_sq (by norm_num)).symm]
          apply Real.sqrt_le_sqrt; norm_num
        nlinarith [hsq]
      have hORrr : (4:ℝ) ≤ (ORAND:ℝ) := by push_cast at hORr; linarith
      linarith [hORrr, hszeq, hge2, hgoal]
  · have h5 : (5:ℝ) ≤ (n:ℝ) := by exact_mod_cast hbig
    nlinarith [hORr, hszeq, hANDhalf, hsqn, h5]

theorem theorem2_ii_arith2 (n : ℕ) (hn : 2 ≤ n) (sz ORAND AND : ℕ)
    (hOR : 2*n - 4 ≤ ORAND) (hsum : sz = ORAND + AND)
    (hmat : 2*AND < n →
      2*(n:ℝ) - 2*(AND:ℝ) - 1/2 + Real.sqrt (2*((n:ℝ) - 2*(AND:ℝ)) + ((AND:ℝ) - 1/2)^2)
        ≤ (sz:ℝ)) :
    2*(n:ℝ) + Real.sqrt (2*(n:ℝ) - 4)/3 - 19/6 ≤ (sz:ℝ) := by
  have h2n : ((2*n - 4 : ℕ):ℝ) = 2*(n:ℝ) - 4 := by
    have h4 : 4 ≤ 2*n := by omega
    push_cast [h4]; ring
  have hORr : (2:ℝ)*(n:ℝ) - 4 ≤ (ORAND:ℝ) := by
    have h' : ((2*n-4:ℕ):ℝ) ≤ (ORAND:ℝ) := by exact_mod_cast hOR
    rw [h2n] at h'; exact h'
  have hszeq : (sz:ℝ) = (ORAND:ℝ) + (AND:ℝ) := by rw [hsum]; push_cast; ring
  rcases lt_or_ge (2*AND) n with hlt | hge
  · have hmat' := hmat hlt
    have hsz1 : 2*(n:ℝ) + (AND:ℝ) - 4 ≤ (sz:ℝ) := by nlinarith [hORr, hszeq]
    have hLr : 2*(AND:ℝ) < (n:ℝ) := by exact_mod_cast hlt
    have hAND0 : (0:ℝ) ≤ (AND:ℝ) := by positivity
    have hmm := part6_pointwise2 n hn (AND:ℝ) hAND0 hLr
    have hmaxle : max (2*(n:ℝ) + (AND:ℝ) - 4)
        (2*(n:ℝ) - 2*(AND:ℝ) - 1/2 + Real.sqrt (2*((n:ℝ) - 2*(AND:ℝ)) + ((AND:ℝ) - 1/2)^2)) ≤ (sz:ℝ) :=
      max_le hsz1 hmat'
    linarith [hmm, hmaxle]
  · exact twoL_ge_case2 n hn sz ORAND AND hORr hszeq hge

end ThreshMon

open Cslib.Circuits
namespace ThreshMon

/-- **Theorem 2(ii), reduction form (transposition route).**  Every `{∧,∨}`-circuit `c` computing
`T_n^2` (`n ≥ 2`) has size at least `2n + √(2n−4)/3 − 19/6`, assuming:

* `horBound`: Yao's universal `2n − 4` OR-gate bound;
* `hmat`: the **refined matrix bound** — when `2L < n` (with `L` the AND-count),
  `2n − 2L − 1/2 + √(2(n − 2L) + (L − 1/2)²) ≤ c.size`.

The `hmat` hypothesis is the numeric consequence of applying the refined Lemma 1 (parts iv)–vi)) to
the transposed extracted matrix and the transposition principle; it is discharged from the OR-matrix
extraction in the companion file. -/
theorem theorem2_ii_v2 (n : ℕ) (hn : 2 ≤ n)
    (horBound : ∀ c : Circuit n 1, c.Computes interp (single (threshold n 2)) →
      2 * n - 4 ≤ circuitOpCount isOr c)
    (hmat : ∀ c : Circuit n 1, c.Computes interp (single (threshold n 2)) →
      circuitOpCount isAnd c * 2 < n →
      2*(n:ℝ) - 2*(circuitOpCount isAnd c:ℝ) - 1/2
        + Real.sqrt (2*((n:ℝ) - 2*(circuitOpCount isAnd c:ℝ)) + ((circuitOpCount isAnd c:ℝ) - 1/2)^2)
        ≤ (c.size:ℝ))
    (c : Circuit n 1) (hc : c.Computes interp (single (threshold n 2))) :
    2*(n:ℝ) + Real.sqrt (2*(n:ℝ) - 4)/3 - 19/6 ≤ (c.size:ℝ) := by
  set O := circuitOpCount isOr c with hO
  set L := circuitOpCount isAnd c with hL
  have hOR : 2*n - 4 ≤ O := by rw [hO]; exact horBound c hc
  have hsum : c.size = O + L := by rw [hO, hL]; have h := size_eq_and_add_or c; omega
  have hmat' : 2*L < n → 2*(n:ℝ) - 2*(L:ℝ) - 1/2
        + Real.sqrt (2*((n:ℝ) - 2*(L:ℝ)) + ((L:ℝ) - 1/2)^2) ≤ (c.size:ℝ) := by
    intro hlt
    have hlt' : circuitOpCount isAnd c * 2 < n := by rw [← hL]; omega
    have := hmat c hc hlt'
    rwa [← hL] at this
  exact theorem2_ii_arith2 n hn c.size O L hOR hsum hmat'

end ThreshMon

/-! ### Transposition assembly: refined bound on `Aᵀ` ↦ matrix arm -/

open Cslib.Circuits
namespace ThreshMon

/-- **Theorem 2(ii), matrix arm from the extraction.**  From the extracted matrix `A` (`mm × n`,
`mm ≤ 2L`) of a `T_n^2`-circuit with `2L < n`, the refined Lemma 1 applied to `Aᵀ` gives
`C⁺(Aᵀ) ≥ (n − L − 1) + √(2(n − 2L) + (L − 1/2)²) + 1/2`; combined with transposition
`C⁺(A) = C⁺(Aᵀ) + n − mm` and `C⁺(A) + L ≤ c.size`, this yields the matrix arm
`2n − 2L − 1/2 + √(2(n − 2L) + (L − 1/2)²) ≤ c.size`.

We take the refined numeric consequence on `Aᵀ` as the hypothesis `hrefined` (the OR-combinatorial
content of parts iv)–v)), indexed by the extracted matrix. -/
theorem hmat_of_hrefined (n : ℕ) (hn : 2 ≤ n) (c : Circuit n 1)
    (hc : c.Computes interp (single (threshold n 2)))
    (hLt : circuitOpCount isAnd c * 2 < n)
    (hrefined : ∀ (mm : ℕ) (A : Lin.BMat mm n), mm ≤ 2 * circuitOpCount isAnd c →
      (∀ i, ∃ j, A i j = true) → (∀ j, ∃ i, A i j = true) →
      Lin.RowsIncomparable (fun j i => A i j) →
      Lin.linComplexity A + circuitOpCount isAnd c ≤ c.size →
      ((n - circuitOpCount isAnd c - 1 : ℕ):ℝ)
        + Real.sqrt (2 * ((n - 2*circuitOpCount isAnd c : ℕ):ℝ)
            + ((circuitOpCount isAnd c:ℝ) - 1/2)^2) + 1/2 ≤ (Lin.linComplexity (fun i j => A j i) : ℝ)) :
    2*(n:ℝ) - 2*(circuitOpCount isAnd c:ℝ) - 1/2
      + Real.sqrt (2*((n:ℝ) - 2*(circuitOpCount isAnd c:ℝ))
          + ((circuitOpCount isAnd c:ℝ) - 1/2)^2) ≤ (c.size:ℝ) := by
  obtain ⟨mm, A, hmm, hrow, hcol, hinc, hcost⟩ := Extract.hmatrix_extract c hc hn
  set L := circuitOpCount isAnd c with hL
  have href := hrefined mm A hmm hrow hcol hinc hcost
  -- transposition: C+(AT) + n = C+(A) + mm  => C+(A) = C+(AT) + n - mm
  have htrans := Lin.transpose_principle A hrow hcol
  -- htrans : linComplexity (fun i j => A j i) + n = linComplexity A + mm
  -- => linComplexity A = linComplexity (AT) + n - mm
  have hCA : (Lin.linComplexity A : ℝ) = (Lin.linComplexity (fun i j => A j i) : ℝ) + (n:ℝ) - (mm:ℝ) := by
    have := htrans
    have h1 : (Lin.linComplexity A : ℝ) = (Lin.linComplexity (fun i j => A j i) : ℝ) + (n:ℝ) - (mm:ℝ) := by
      have : (Lin.linComplexity (fun i j => A j i) : ℝ) + (n:ℝ) = (Lin.linComplexity A : ℝ) + (mm:ℝ) := by
        exact_mod_cast htrans
      linarith
    exact h1
  have hcostR : (Lin.linComplexity A : ℝ) + (L:ℝ) ≤ (c.size:ℝ) := by
    rw [hL]; exact_mod_cast hcost
  have hmmR : (mm:ℝ) ≤ 2*(L:ℝ) := by rw [hL]; exact_mod_cast hmm
  -- n - 2L (nat) relates to (n:ℝ) - 2L
  have h2Ln : 2*L < n := by rw [hL]; omega
  have hargcast : ((n - 2*circuitOpCount isAnd c : ℕ):ℝ) = (n:ℝ) - 2*(L:ℝ) := by
    rw [hL, Nat.cast_sub (by omega : 2*L ≤ n)]; push_cast; ring
  have hargcast2 : ((n - circuitOpCount isAnd c - 1 : ℕ):ℝ) = (n:ℝ) - (L:ℝ) - 1 := by
    rw [hL, Nat.cast_sub (by omega : 1 ≤ n - L), Nat.cast_sub (by omega : L ≤ n)]
    push_cast; ring
  rw [hargcast, hargcast2] at href
  -- Now: (n - L - 1) + sqrt(...) + 1/2 <= C+(AT) ; C+(A)=C+(AT)+n-mm ; C+(A)+L<=sz ; mm<=2L
  rw [hCA] at hcostR
  nlinarith [href, hcostR, hmmR]

end ThreshMon

/-! ### From the operand-pair count to the refined count (`r = |B0|`, `p = C(|B0|,2)`) -/

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting
variable {nc nr : ℕ}

theorem choose_two_succ (k : ℕ) : (k+1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ]; simp [Nat.choose_one_right, Nat.add_comm]
theorem choose_two_add (b0 b1 : ℕ) :
    (b0 + b1).choose 2 = b1.choose 2 + b0 * b1 + b0.choose 2 := by
  induction b1 with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Nat.choose_succ_succ, ih, Nat.choose_one_right, choose_two_succ]; ring

/-- The existing `H ≤ C(β,2)` count, rewritten via `β = |B0|+|B1|` into the refined form with
`r = |B0|`, `p = C(|B0|,2)`. -/
theorem count_of_opPair {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    (heavyRows A).card ≤ (B1 hbin hρ).card.choose 2
      + (B0 hbin hρ).card * (B1 hbin hρ).card + (B0 hbin hρ).card * ((B0 hbin hρ).card - 1) / 2 := by
  classical
  have hH := opPair_injOn_heavy hinc hbin hρ
  rw [Finset.card_powersetCard] at hH
  have hB : (B0 hbin hρ).card + (B1 hbin hρ).card = (operandSupports hbin hρ).card :=
    B0_B1_card hbin hρ
  set b0 := (B0 hbin hρ).card
  set b1 := (B1 hbin hρ).card
  have hβ : (operandSupports hbin hρ).card = b0 + b1 := by rw [← hB]
  rw [hβ, choose_two_add (b0) (b1), Nat.choose_two_right b0] at hH
  exact hH

/-- **Refined counting hypothesis from `|B0| ≤ r` and `C(|B0|,2) ≤ p`.**  The operand-pair count
`H ≤ C(|B0|+|B1|,2)` rewrites (Pascal) to `C(|B1|,2) + |B0|·|B1| + C(|B0|,2)`, which is bounded by
`C(|B1|,2) + r·|B1| + p` as soon as `|B0| ≤ r` and `C(|B0|,2) ≤ p`.  This is exactly the paper's
reduction of Lemma 1's refined count to the family bound `r` and the weight-`2` count `p`. -/
theorem hcount_of_B0 {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    (r p : ℕ) (hB0r : (B0 hbin hρ).card ≤ r)
    (hB0p : (B0 hbin hρ).card * ((B0 hbin hρ).card - 1) / 2 ≤ p) :
    (heavyRows A).card ≤ (B1 hbin hρ).card.choose 2
      + r * (B1 hbin hρ).card + p := by
  have h := count_of_opPair hinc hbin hρ
  have hmono : (B0 hbin hρ).card * (B1 hbin hρ).card ≤ r * (B1 hbin hρ).card :=
    Nat.mul_le_mul_right _ hB0r
  omega

end Counting
end Circuit
end Lin
end ThreshMon


/-! ### Refined Lemma 1 with `q ≤ 1` (the conclusion of part (iv)) -/

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting
variable {nc nr : ℕ}

/-- **Refined Lemma 1 with at most one weight-`1` row.**  This packages `refined_lemma1_binary` for the
case furnished by paragraph (iv) of the paper's proof: the number of weight-`1` rows is at most one.
The bound is stated with `q = lightRows A` (the actual light-row count) so it can be applied directly
once `lightRows A` is bounded by `1`. -/
theorem refined_lemma1_q_le_one {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    (p r : ℕ)
    (hpq : p ≤ nr - (lightRows A).card) (hr1 : 1 ≤ r) (hrq : r + (lightRows A).card ≤ nr)
    (hnr2 : 2 ≤ nr)
    (hcount : (heavyRows A).card ≤ (B1 hbin hρ).card.choose 2
        + r * (B1 hbin hρ).card + p) :
    ((nr - r - (lightRows A).card : ℕ) : ℝ)
      + Real.sqrt (2 * ((nr - p - (lightRows A).card : ℕ):ℝ) + ((r:ℝ) - 1/2)^2) + 1/2
      ≤ (C.complexity : ℝ) :=
  refined_lemma1_binary hinc hbin hρ (lightRows A).card p r rfl hpq hr1 hrq hnr2 hcount

end Counting
end Circuit
end Lin

/-- **Part (vi) pointwise arithmetic, `q = 0` case.**  The refined bound
`2n − L + √(2(n − 2L) + (L − 1/2)²) − 1/2` with the elementary `2n + L − 4` reaches the target.  It
is exactly `part6_pointwise`'s arm shifted up by `1` (same square-root argument), so it follows
immediately.  This is the arithmetic used when the `∧`-argument-sum matrix has **no** weight-`1` row. -/
theorem part6_pointwise_q0 (n : ℕ) (hn : 2 ≤ n) (L : ℝ) (hL0 : 0 ≤ L) (hL : 2*L < (n:ℝ)) :
    2*(n:ℝ) + Real.sqrt (2*(n:ℝ) - 4)/3 - 19/6 ≤
      max (2*(n:ℝ) + L - 4)
        (2*(n:ℝ) - L + Real.sqrt (2*((n:ℝ) - 2*L) + (L - 1/2)^2) - 1/2) := by
  have h := part6_pointwise n hn L hL0 hL
  have harg : (2*((n:ℝ) - 2*L) + (L - 1/2)^2) = (2*(n:ℝ) + L^2 - 5*L + 1/4) := by ring
  have harm : (2*(n:ℝ) - L + Real.sqrt (2*((n:ℝ) - 2*L) + (L - 1/2)^2) - 1/2)
      = (2*(n:ℝ) - L - 3/2 + Real.sqrt (2*(n:ℝ) + L^2 - 5*L + 1/4)) + 1 := by
    rw [harg]; ring
  rw [harm]
  exact le_trans h (max_le_max_left _ (by linarith))

theorem part6_pointwise_q (n : ℕ) (hn : 3 ≤ n) (L : ℝ) (q : ℕ) (hq1 : q ≤ 1)
    (hL0 : 0 ≤ L) (hL : 2*L + (q:ℝ) < (n:ℝ)) :
    2*(n:ℝ) + Real.sqrt (2*(n:ℝ) - 4)/3 - 19/6 ≤
      max (2*(n:ℝ) + L - 4)
        (2*(n:ℝ) - L - (q:ℝ) + Real.sqrt (2*((n:ℝ) - 2*L - (q:ℝ)) + (L - 1/2)^2) - 1/2) := by
  interval_cases q
  · push_cast at hL ⊢
    have h := part6_pointwise_q0 n (by omega) L hL0 (by linarith)
    simpa using h
  · push_cast at hL ⊢
    set nr : ℝ := (n:ℝ) with hnrdef
    set r : ℝ := Real.sqrt (2*nr - 4) with hrdef
    have h2n : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hn3 : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hr2 : r^2 = 2*nr - 4 := by rw [hrdef]; exact Real.sq_sqrt (by rw [hnrdef]; linarith)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    set T : ℝ := r/3 + 5/6 with hTdef
    set tgt : ℝ := 2*nr + r/3 - 19/6 with htgtdef
    have hf1T : 2*nr + T - 4 = tgt := by rw [hTdef, htgtdef]; ring
    by_cases hcase : T ≤ L
    · apply le_max_of_le_left; rw [← hf1T]; linarith
    · push Not at hcase
      apply le_max_of_le_right
      -- q=1 arm: 2n - L - 1 + sqrt(2(n-2L-1)+(L-.5)^2) - .5
      -- = (2nr - nr/... ) let's set A = 2(nr-2L-1)+(L-.5)^2, Bv = L + r/3 - something
      set A : ℝ := 2*(nr - 2*L - 1) + (L - 1/2)^2 with hAdef
      set Bv : ℝ := L + r/3 - 5/3 with hBdef
      have hA0 : 0 ≤ A := by rw [hAdef]; nlinarith [sq_nonneg (L-1/2), hL, hnrdef]
      by_cases hB : Bv ≤ 0
      · have : Bv ≤ Real.sqrt A := le_trans hB (Real.sqrt_nonneg A)
        have hb : 2*nr - L - 1 - 1/2 + Bv = tgt := by rw [hBdef, htgtdef]; ring
        linarith [this, hb]
      · push Not at hB
        have hB2 : Bv^2 ≤ A := by
          have hTL : T - L ≥ 0 := by linarith
          rw [hAdef, hBdef]
          nlinarith [hr2, hTL, hTdef, hr0, sq_nonneg (L - 1/2), mul_nonneg hTL (le_of_lt hB),
                     sq_nonneg (r - 1), sq_nonneg (r - 4), hnrdef, hn3]
        have hsqrtB : Bv ≤ Real.sqrt A := by
          calc Bv ≤ |Bv| := le_abs_self Bv
            _ = Real.sqrt (Bv^2) := (Real.sqrt_sq_eq_abs Bv).symm
            _ ≤ Real.sqrt A := Real.sqrt_le_sqrt hB2
        have hb : 2*nr - L - 1 - 1/2 + Bv = tgt := by rw [hBdef, htgtdef]; ring
        linarith [hsqrtB, hb]

theorem part6_pointwise_q2 (n : ℕ) (hn : 2 ≤ n) (L : ℝ) (q : ℕ) (hq1 : q ≤ 1)
    (hL0 : 0 ≤ L) (hL : 2*L < (n:ℝ)) :
    2*(n:ℝ) + Real.sqrt (2*(n:ℝ) - 4)/3 - 19/6 ≤
      max (2*(n:ℝ) + L - 4)
        (2*(n:ℝ) - 2*L - (q:ℝ) + Real.sqrt (2*((n:ℝ) - 2*L) + (L - 1/2)^2) + 1/2) := by
  have h := part6_pointwise2 n hn L hL0 hL
  interval_cases q
  · push_cast
    refine le_trans h (max_le_max_left _ ?_)
    nlinarith [le_max_right (2*(n:ℝ) + L - 4)
      (2*(n:ℝ) - 2*L - 1/2 + Real.sqrt (2*((n:ℝ) - 2*L) + (L - 1/2)^2))]
  · push_cast
    refine le_trans h (max_le_max_left _ ?_)
    nlinarith [le_max_right (2*(n:ℝ) + L - 4)
      (2*(n:ℝ) - 2*L - 1/2 + Real.sqrt (2*((n:ℝ) - 2*L) + (L - 1/2)^2))]

theorem theorem2_ii_arith_q (n : ℕ) (hn : 2 ≤ n) (sz ORAND L q : ℕ) (hq1 : q ≤ 1)
    (hOR : 2*n - 4 ≤ ORAND) (hsum : sz = ORAND + L)
    (hmat : 2*L < n →
      2*(n:ℝ) - 2*(L:ℝ) - (q:ℝ) + Real.sqrt (2*((n:ℝ) - 2*(L:ℝ)) + ((L:ℝ) - 1/2)^2) + 1/2
        ≤ (sz:ℝ)) :
    2*(n:ℝ) + Real.sqrt (2*(n:ℝ) - 4)/3 - 19/6 ≤ (sz:ℝ) := by
  have h2n : ((2*n - 4 : ℕ):ℝ) = 2*(n:ℝ) - 4 := by
    have h4 : 4 ≤ 2*n := by omega
    push_cast [h4]; ring
  have hORr : (2:ℝ)*(n:ℝ) - 4 ≤ (ORAND:ℝ) := by
    have h' : ((2*n-4:ℕ):ℝ) ≤ (ORAND:ℝ) := by exact_mod_cast hOR
    rw [h2n] at h'; exact h'
  have hszeq : (sz:ℝ) = (ORAND:ℝ) + (L:ℝ) := by rw [hsum]; push_cast; ring
  rcases lt_or_ge (2*L) n with hlt | hge
  · have hmat' := hmat hlt
    have hsz1 : 2*(n:ℝ) + (L:ℝ) - 4 ≤ (sz:ℝ) := by nlinarith [hORr, hszeq]
    have hLr : 2*(L:ℝ) < (n:ℝ) := by exact_mod_cast hlt
    have hL0 : (0:ℝ) ≤ (L:ℝ) := by positivity
    have hmm := part6_pointwise_q2 n hn (L:ℝ) q hq1 hL0 hLr
    have hmaxle : max (2*(n:ℝ) + (L:ℝ) - 4)
        (2*(n:ℝ) - 2*(L:ℝ) - (q:ℝ) + Real.sqrt (2*((n:ℝ) - 2*(L:ℝ)) + ((L:ℝ) - 1/2)^2) + 1/2) ≤ (sz:ℝ) :=
      max_le hsz1 hmat'
    linarith [hmm, hmaxle]
  · exact twoL_ge_case2 n hn sz ORAND L hORr hszeq hge

theorem theorem2_ii_via_partiv (n : ℕ) (hn : 2 ≤ n) (c : Circuit n 1)
    (hc : c.Computes interp (single (threshold n 2)))
    (horBound : 2*n - 4 ≤ circuitOpCount isOr c)
    (q : ℕ) (hq1 : q ≤ 1)
    (href : circuitOpCount isAnd c * 2 < n →
      2*(n:ℝ) - 2*(circuitOpCount isAnd c:ℝ) - (q:ℝ)
        + Real.sqrt (2*((n:ℝ) - 2*(circuitOpCount isAnd c:ℝ)) + ((circuitOpCount isAnd c:ℝ) - 1/2)^2) + 1/2
        ≤ (c.size:ℝ)) :
    2*(n:ℝ) + Real.sqrt (2*(n:ℝ) - 4)/3 - 19/6 ≤ (c.size:ℝ) := by
  set O := circuitOpCount isOr c with hO
  set L := circuitOpCount isAnd c with hL
  have hOR : 2*n - 4 ≤ O := by rw [hO]; exact horBound
  have hsum : c.size = O + L := by rw [hO, hL]; have h := size_eq_and_add_or c; omega
  have hmat : 2*L < n → 2*(n:ℝ) - 2*(L:ℝ) - (q:ℝ)
      + Real.sqrt (2*((n:ℝ) - 2*(L:ℝ)) + ((L:ℝ) - 1/2)^2) + 1/2 ≤ (c.size:ℝ) := by
    intro hlt
    exact href (by omega)
  exact theorem2_ii_arith_q n hn c.size O L q hq1 hOR hsum hmat

end ThreshMon


/-!
# Part (iv) of the proof of Theorem 2: bounding the weight-`1` rows of `Aᵀ`

Formalises paragraph (iv) of Sergeev's proof of Theorem 2: for **any** circuit computing `T_n^2`,
**at most one variable occurs in exactly one `∧`-gate argument slot** (`no_two_unit_faithful`).  The
model is the paper's genuine one: the argument functions `g_{i,α}` are arbitrary wires, possibly
input variables or the outputs of nested `∧`-gates (no OR-sum normal form is assumed).

The argument (`no_two_unit_faithful`) follows the paper:

* step 1 (`descend_opposite`): two slot-unique variables occur in **opposite argument slots of one
  common `∧`-gate** — a descent through the full `expand` semantics, where an OR-leaf of an argument
  is either a variable term or a nested `∧`-gate, so no normal form is needed;
* step 2 (`change_witness` + `indep_below`): a third variable `x₃` forces both arguments of that
  common gate to read `x₃` (all gates below it avoid the slot-unique variables), so that gate — and
  hence the output — is `true` at the weight-`1` input `{x₃}`, contradiction.

(The earlier `two_unit_same_gate`/`no_two_unit` lemmas below are the OR-sum-normal-form variants,
kept only for the `IsOrSum` setting; the headline results use the faithful versions.)

Supporting faithful lemmas: `descend_opposite`, `change_witness`, `indep_below`, `gate_eq_of_mem`,
together with `eq_unique_slot`, `two_slots_contra`, `pval_output_iff`.

## Main results

* `no_two_unit_faithful`: the contradiction — no two distinct variables are both slot-unique;
* `unitVars_card_le_one`: at most one variable is slot-unique (`unitVars` is the set of such);
* `slotMat`: the paper's matrix `Aᵀ` (rows = variables, columns = `∧`-argument slots `(i, α)`);
* `lightRows_slotMat_card_le_one`: `Aᵀ` has at most one weight-`1` row — literally the paper's
  statement "the matrix `Aᵀ` cannot contain two rows of weight 1";
* `lightRows_card_le_lightCols`, `lightCols_eq_lightRows_transpose`: the standard injection giving
  that the number of weight-`1` rows of any matrix `A` with incomparable rows is at most the number
  of weight-`1` rows of `Aᵀ` (Lemma 1's `q` is therefore also `≤ 1`);
* in `ThreshMon.Theorem2ii`: `refined_lemma1_q_le_one`, the refined Lemma-1 bound specialised to the
  `q ≤ 1` case furnished by this file.
-/

open Cslib.Circuits
namespace ThreshMon
namespace Extract

variable {n : ℕ}


/-- A variable `j` is *slot-occurring* in a gate-argument slot `(g, k)`: the gate is an `∧`-gate and
`j` appears in the `k`-th argument's OR-sum. -/
def slotHas {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n)
    (s : Fin gc × Fin 2) : Prop :=
  (p.lines s.1).op = GateOp.and ∧ j ∈ ovars p (argW p s.1 s.2)

/-- The set of `∧`-gate argument slots containing variable `j`. -/
noncomputable def slotOcc {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n) :
    Finset (Fin gc × Fin 2) := by
  classical
  exact (Finset.univ.filter (fun s : Fin gc × Fin 2 => slotHas p j s))

theorem mem_slotOcc {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n)
    (s : Fin gc × Fin 2) : s ∈ slotOcc p j ↔ slotHas p j s := by
  classical
  simp [slotOcc]

/-- If `j` is slot-unique in an `∧`-gate, it cannot appear in both of the gate's two arguments. -/
theorem two_slots_contra {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n)
    (m : Fin gc) {k₁ k₂ : Fin 2} (hkk : k₁ ≠ k₂)
    (hcard : (slotOcc p j).card = 1)
    (s1 : slotHas p j ⟨m, k₁⟩) (s2 : slotHas p j ⟨m, k₂⟩) : False := by
  classical
  have hsub : ({⟨m, k₁⟩, ⟨m, k₂⟩} : Finset (Fin gc × Fin 2)) ⊆ slotOcc p j := by
    intro s hs
    rw [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact (mem_slotOcc p j _).mpr s1
    · exact (mem_slotOcc p j _).mpr s2
  have hne' : (⟨m, k₁⟩ : Fin gc × Fin 2) ≠ ⟨m, k₂⟩ := by
    intro h; exact hkk (congrArg Prod.snd h)
  have h2 : 2 ≤ (slotOcc p j).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne'] at this
  omega

/-- **Step 1 of part (iv).**  If two distinct variables `j₁, j₂` each occur in exactly one `∧`-gate
argument slot, and every `∧`-gate argument is an OR-sum of variables, then those two slots are the
two inputs of one common `∧`-gate. -/
theorem two_unit_same_gate {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    (hsum : ∀ (m : Fin gc) (k : Fin 2), (p.lines m).op = GateOp.and → IsOrSum p (argW p m k))
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (h₁ : (slotOcc p j₁).card = 1) (h₂ : (slotOcc p j₂).card = 1) :
    ∃ m : Fin gc, Sum.inr m ∈ oleaves p o ∧
      ((slotHas p j₁ ⟨m, 0⟩ ∧ slotHas p j₂ ⟨m, 1⟩) ∨
      (slotHas p j₁ ⟨m, 1⟩ ∧ slotHas p j₂ ⟨m, 0⟩)) := by
  classical
  have hout : pval p o (bIndicator ({j₁, j₂} : Finset (Fin n))) = true := by
    rw [hcomp, threshold_two_two j₁ j₂ hne]
  rw [expand] at hout
  obtain ⟨L, hL, hval⟩ := hout
  have hov : ovars p o = ∅ := ovars_output_empty p o hn hcomp
  rcases L with t | m
  · exfalso
    have : t ∈ ovars p o := (mem_ovars p o t).mpr hL
    rw [hov] at this; exact absurd this (by simp)
  · have hand : (p.lines m).op = GateOp.and := oleaves_inr_is_and p o m hL
    have hu : pval p (Wire.gate m) (bIndicator ({j₁, j₂} : Finset (Fin n))) = true := hval
    rw [pval_gate_and p m hand, Bool.and_eq_true] at hu
    have mem0 : j₁ ∈ ovars p (arg0 p m) ∨ j₂ ∈ ovars p (arg0 p m) := by
      obtain ⟨j, hj, hx⟩ := (pval_orSum p (hsum m 0 hand) _).mp hu.1
      rw [bIndicator_apply, decide_eq_true_eq] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact Or.inl (h ▸ hj)
      · exact Or.inr (Finset.mem_singleton.mp h ▸ hj)
    have mem1 : j₁ ∈ ovars p (arg1 p m) ∨ j₂ ∈ ovars p (arg1 p m) := by
      obtain ⟨j, hj, hx⟩ := (pval_orSum p (hsum m 1 hand) _).mp hu.2
      rw [bIndicator_apply, decide_eq_true_eq] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact Or.inl (h ▸ hj)
      · exact Or.inr (Finset.mem_singleton.mp h ▸ hj)
    have sh : ∀ (k : Fin 2) (j : Fin n), j ∈ ovars p (argW p m k) → slotHas p j ⟨m, k⟩ :=
      fun k j h => ⟨hand, h⟩
    have ha0 : argW p m 0 = arg0 p m := argW_zero p m
    have ha1 : argW p m 1 = arg1 p m := argW_one p m
    rcases mem0 with h0 | h0 <;> rcases mem1 with h1 | h1
    · exfalso
      exact two_slots_contra p j₁ m (k₁ := 0) (k₂ := 1) (by decide) h₁
        (sh 0 j₁ (by rw [ha0]; exact h0)) (sh 1 j₁ (by rw [ha1]; exact h1))
    · exact ⟨m, hL, Or.inl ⟨sh 0 j₁ (by rw [ha0]; exact h0), sh 1 j₂ (by rw [ha1]; exact h1)⟩⟩
    · exact ⟨m, hL, Or.inr ⟨sh 1 j₁ (by rw [ha1]; exact h1), sh 0 j₂ (by rw [ha0]; exact h0)⟩⟩
    · exfalso
      exact two_slots_contra p j₂ m (k₁ := 0) (k₂ := 1) (by decide) h₂
        (sh 0 j₂ (by rw [ha0]; exact h0)) (sh 1 j₂ (by rw [ha1]; exact h1))

/-- For an OR-sum wire, `pval` is `false` iff all variables of `ovars` are `false`. -/
theorem pval_orSum_false_iff {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) {w : Wire n gc}
    (hw : IsOrSum p w) (x : Fin n → Bool) :
    pval p w x = false ↔ ∀ i ∈ ovars p w, x i = false := by
  constructor
  · intro h i hi
    cases hx : x i with
    | false => rfl
    | true => exact absurd ((pval_orSum p hw x).mpr ⟨i, hi, hx⟩) (by rw [h]; simp)
  · intro h
    cases hp : pval p w x with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hxi⟩ := (pval_orSum p hw x).mp hp
      rw [h i hi] at hxi; exact absurd hxi (by simp)

/-- Independence: for an OR-sum wire, the value depends only on the values at `ovars`. -/
theorem pval_orSum_congr {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) {w : Wire n gc}
    (hw : IsOrSum p w) {x y : Fin n → Bool} (hxy : ∀ i ∈ ovars p w, x i = y i) :
    pval p w x = pval p w y := by
  cases hx : pval p w x with
  | false =>
    have hxf : pval p w x = false := hx
    have : pval p w y = false := by
      rw [pval_orSum_false_iff p hw] at hxf ⊢
      intro i hi; rw [← hxy i hi]; exact hxf i hi
    simp only [hx, this]
  | true =>
    have : pval p w y = true := by
      obtain ⟨i, hi, hxi⟩ := (pval_orSum p hw x).mp hx
      exact (pval_orSum p hw y).mpr ⟨i, hi, by rw [← hxy i hi]; exact hxi⟩
    simp only [hx, this]



variable {n : ℕ}

theorem ind_agree {j₁ j₃ a : Fin n} (ha : a ≠ j₁) :
    bIndicator ({j₁, j₃} : Finset (Fin n)) a = bIndicator ({j₃} : Finset (Fin n)) a := by
  simp [bIndicator_apply, Finset.mem_insert, Finset.mem_singleton, ha]

theorem pval_output_iff {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hov : ovars p o = ∅) (x : Fin n → Bool) :
    pval p o x = true ↔ ∃ i : Fin gc, Sum.inr i ∈ oleaves p o ∧ pval p (Wire.gate i) x = true := by
  constructor
  · intro hp
    rw [expand] at hp
    obtain ⟨L, hL, hval⟩ := hp
    rcases L with t | i
    · exfalso
      have : t ∈ ovars p o := (mem_ovars p o t).mpr hL
      rw [hov] at this; exact absurd this (by simp)
    · exact ⟨i, hL, hval⟩
  · rintro ⟨i, hi, hval⟩
    rw [expand]; exact ⟨Sum.inr i, hi, hval⟩

theorem eq_unique_slot {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) {j : Fin n}
    (hcard : (slotOcc p j).card = 1) {s s' : Fin gc × Fin 2}
    (hs : slotHas p j s) (hs' : slotHas p j s') : s = s' := by
  classical
  have hsmem : s ∈ slotOcc p j := (mem_slotOcc p j s).mpr hs
  have hs'mem : s' ∈ slotOcc p j := (mem_slotOcc p j s').mpr hs'
  rw [Finset.card_eq_one] at hcard
  obtain ⟨a, ha⟩ := hcard
  rw [ha, Finset.mem_singleton] at hsmem hs'mem
  rw [hsmem, hs'mem]

theorem not_mem_args_of_ne {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) {j : Fin n}
    (hcard : (slotOcc p j).card = 1) {m : Fin gc} {k : Fin 2} (hk : slotHas p j ⟨m, k⟩)
    {i : Fin gc} (hi : i ≠ m) (t : Fin 2) (hand : (p.lines i).op = GateOp.and) :
    j ∉ ovars p (argW p i t) := by
  intro hmem
  have hs' : slotHas p j ⟨i, t⟩ := ⟨hand, hmem⟩
  have := eq_unique_slot p hcard hk hs'
  exact hi (congrArg Prod.fst this).symm

theorem gate_indep {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (i : Fin gc)
    (hand : (p.lines i).op = GateOp.and)
    (hsum : ∀ (m : Fin gc) (k : Fin 2), (p.lines m).op = GateOp.and → IsOrSum p (argW p m k))
    {j₁ j₃ : Fin n} (h1a : j₁ ∉ ovars p (argW p i 0)) (h1b : j₁ ∉ ovars p (argW p i 1)) :
    pval p (Wire.gate i) (bIndicator ({j₁, j₃} : Finset (Fin n)))
      = pval p (Wire.gate i) (bIndicator ({j₃} : Finset (Fin n))) := by
  rw [pval_gate_and p i hand, pval_gate_and p i hand]
  congr 1
  · apply pval_orSum_congr p (hsum i 0 hand); intro a ha; exact ind_agree (fun h => h1a (h ▸ ha))
  · apply pval_orSum_congr p (hsum i 1 hand); intro a ha; exact ind_agree (fun h => h1b (h ▸ ha))





variable {n : ℕ}

/-- If the output is true at `{j₁,j₃}` and false at `{j₃}`, then the witness `∧`-leaf `i` has `j₁`
in one of its arguments. -/
theorem witness_has_unit {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hov : ovars p o = ∅)
    (hsum : ∀ (m : Fin gc) (k : Fin 2), (p.lines m).op = GateOp.and → IsOrSum p (argW p m k))
    {j₁ j₃ : Fin n} (hj13 : j₁ ≠ j₃)
    (hT : pval p o (bIndicator ({j₁, j₃} : Finset (Fin n))) = true)
    (hF : pval p o (bIndicator ({j₃} : Finset (Fin n))) = false) :
    ∃ i : Fin gc, Sum.inr i ∈ oleaves p o ∧ (p.lines i).op = GateOp.and ∧
      pval p (Wire.gate i) (bIndicator ({j₁, j₃} : Finset (Fin n))) = true ∧
      (j₁ ∈ ovars p (argW p i 0) ∨ j₁ ∈ ovars p (argW p i 1)) := by
  classical
  obtain ⟨i, hi, hu⟩ := (pval_output_iff p o hov _).mp hT
  have hand : (p.lines i).op = GateOp.and := oleaves_inr_is_and p o i hi
  refine ⟨i, hi, hand, hu, ?_⟩
  by_contra hcon
  push_neg at hcon
  have hji0 : j₁ ∉ ovars p (argW p i 0) := hcon.1
  have hji1 : j₁ ∉ ovars p (argW p i 1) := hcon.2
  have heq := gate_indep p i hand hsum hji0 hji1 (j₁ := j₁) (j₃ := j₃)
  have hu3 : pval p (Wire.gate i) (bIndicator ({j₃} : Finset (Fin n))) = true := by
    rw [← heq]; exact hu
  have : pval p o (bIndicator ({j₃} : Finset (Fin n))) = true :=
    (pval_output_iff p o hov _).mpr ⟨i, hi, hu3⟩
  rw [hF] at this; exact absurd this (by simp)



variable {n : ℕ}

/-- If `j` occurs in slot `(m,k)` (uniquely) and in the `∧`-gate `i`'s argument slot `(i,t)`, then
`i = m`. -/
theorem witness_gate_eq {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) {j : Fin n}
    (hcard : (slotOcc p j).card = 1) {m : Fin gc} {k : Fin 2} (hk : slotHas p j ⟨m, k⟩)
    {i : Fin gc} (hand : (p.lines i).op = GateOp.and) (t : Fin 2) (hjt : j ∈ ovars p (argW p i t)) :
    i = m := by
  have hs : slotHas p j ⟨i, t⟩ := ⟨hand, hjt⟩
  exact (congrArg Prod.fst (eq_unique_slot p hcard hk hs)).symm

/-- **Part (iv), main conclusion.**  At most one variable can be slot-unique. -/
theorem no_two_unit {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn3 : 3 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    (hsum : ∀ (m : Fin gc) (k : Fin 2), (p.lines m).op = GateOp.and → IsOrSum p (argW p m k))
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (h₁ : (slotOcc p j₁).card = 1) (h₂ : (slotOcc p j₂).card = 1) : False := by
  classical
  have hn2 : 2 ≤ n := by omega
  obtain ⟨m, hLm, hcases⟩ := two_unit_same_gate p o hn2 hcomp hsum hne h₁ h₂
  have hand : (p.lines m).op = GateOp.and := oleaves_inr_is_and p o m hLm
  have hov : ovars p o = ∅ := ovars_output_empty p o hn2 hcomp
  -- Fix the orientation: j₁ in argW m a, j₂ in argW m b, a ≠ b.
  obtain ⟨a, b, hab, hslot1, hslot2⟩ :
      ∃ a b : Fin 2, a ≠ b ∧ slotHas p j₁ ⟨m, a⟩ ∧ slotHas p j₂ ⟨m, b⟩ := by
    rcases hcases with ⟨x, y⟩ | ⟨x, y⟩
    · exact ⟨0, 1, by decide, x, y⟩
    · exact ⟨1, 0, by decide, x, y⟩
  -- pick j₃ ∉ {j₁, j₂}
  obtain ⟨j₃, hj3a, hj3b⟩ : ∃ j₃ : Fin n, j₃ ≠ j₁ ∧ j₃ ≠ j₂ := by
    have hlt : ({j₁, j₂} : Finset (Fin n)).card < Fintype.card (Fin n) := by
      rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton,
          Fintype.card_fin]; omega
    obtain ⟨j₃, _, hj3⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_insert, Finset.mem_singleton] at hj3
    push_neg at hj3
    exact ⟨j₃, hj3.1, hj3.2⟩
  have hj13 : j₁ ≠ j₃ := hj3a.symm
  have hj23 : j₂ ≠ j₃ := hj3b.symm
  -- j₁ ∉ argW m b, j₂ ∉ argW m a
  have hj1notb : j₁ ∉ ovars p (argW p m b) := by
    intro hmem
    have hs : slotHas p j₁ (⟨m, b⟩ : Fin gc × Fin 2) := ⟨hand, hmem⟩
    exact hab (congrArg Prod.snd (eq_unique_slot p h₁ hslot1 hs))
  have hj2nota : j₂ ∉ ovars p (argW p m a) := by
    intro hmem
    have hs : slotHas p j₂ (⟨m, a⟩ : Fin gc × Fin 2) := ⟨hand, hmem⟩
    exact hab (congrArg Prod.snd (eq_unique_slot p h₂ hslot2 hs)).symm
  by_cases hout3 : pval p o (bIndicator ({j₃} : Finset (Fin n))) = true
  · rw [hcomp, threshold_two_one hn2 j₃] at hout3; exact absurd hout3 (by simp)
  · have hout3f : pval p o (bIndicator ({j₃} : Finset (Fin n))) = false := by
      cases h : pval p o (bIndicator ({j₃} : Finset (Fin n))) <;> simp_all
    have hout13 : pval p o (bIndicator ({j₁, j₃} : Finset (Fin n))) = true := by
      rw [hcomp, threshold_two_two j₁ j₃ hj13]
    have hout23 : pval p o (bIndicator ({j₂, j₃} : Finset (Fin n))) = true := by
      rw [hcomp, threshold_two_two j₂ j₃ hj23]
    obtain ⟨i₁, hi₁, hand₁, hu₁, hj1in⟩ := witness_has_unit p o hov hsum hj13 hout13 hout3f
    obtain ⟨i₂, hi₂, hand₂, hu₂, hj2in⟩ := witness_has_unit p o hov hsum hj23 hout23 hout3f
    have hi₁m : i₁ = m := by
      rcases hj1in with h | h
      · exact witness_gate_eq p h₁ hslot1 hand₁ 0 (by rwa [argW_zero])
      · exact witness_gate_eq p h₁ hslot1 hand₁ 1 (by rwa [argW_one])
    have hi₂m : i₂ = m := by
      rcases hj2in with h | h
      · exact witness_gate_eq p h₂ hslot2 hand₂ 0 (by rwa [argW_zero])
      · exact witness_gate_eq p h₂ hslot2 hand₂ 1 (by rwa [argW_one])
    -- rewrite witnesses to m
    rw [hi₁m] at hu₁
    rw [hi₂m] at hu₂
    -- hu₁ : u_m true at {j₁,j₃}; hu₂ : u_m true at {j₂,j₃}
    rw [pval_gate_and p m hand, Bool.and_eq_true] at hu₁ hu₂
    have hb_true_1 : pval p (argW p m b) (bIndicator ({j₁, j₃} : Finset (Fin n))) = true := by
      revert hu₁; fin_cases a <;> fin_cases b <;> simp_all
    have ha_true_2 : pval p (argW p m a) (bIndicator ({j₂, j₃} : Finset (Fin n))) = true := by
      revert hu₂; fin_cases a <;> fin_cases b <;> simp_all
    have hj3_in_b : j₃ ∈ ovars p (argW p m b) := by
      obtain ⟨v, hv, htv⟩ := (pval_orSum p (hsum m b hand) _).mp hb_true_1
      rw [bIndicator_apply, decide_eq_true_eq] at htv
      rcases Finset.mem_insert.mp htv with h | h
      · exact absurd (h ▸ hv) hj1notb
      · rw [Finset.mem_singleton] at h; exact h ▸ hv
    have hj3_in_a : j₃ ∈ ovars p (argW p m a) := by
      obtain ⟨v, hv, htv⟩ := (pval_orSum p (hsum m a hand) _).mp ha_true_2
      rw [bIndicator_apply, decide_eq_true_eq] at htv
      rcases Finset.mem_insert.mp htv with h | h
      · exact absurd (h ▸ hv) hj2nota
      · rw [Finset.mem_singleton] at h; exact h ▸ hv
    -- u_m true at {j₃}
    have atrue : pval p (argW p m a) (bIndicator ({j₃} : Finset (Fin n))) = true :=
      (pval_orSum p (hsum m a hand) _).mpr ⟨j₃, hj3_in_a, by simp⟩
    have btrue : pval p (argW p m b) (bIndicator ({j₃} : Finset (Fin n))) = true :=
      (pval_orSum p (hsum m b hand) _).mpr ⟨j₃, hj3_in_b, by simp⟩
    have hum3 : pval p (Wire.gate m) (bIndicator ({j₃} : Finset (Fin n))) = true := by
      rw [pval_gate_and p m hand, Bool.and_eq_true]
      revert atrue btrue
      fin_cases a <;> fin_cases b <;> simp_all [argW_zero, argW_one]
    have : pval p o (bIndicator ({j₃} : Finset (Fin n))) = true :=
      (pval_output_iff p o hov _).mpr ⟨m, hLm, hum3⟩
    rw [hout3f] at this; exact absurd this (by simp)

/-- **Minimal-gate variable-leaf lemma.**  If `k` is an `∧`-gate true at `P` and is minimal
among `∧`-gates true at `P`, then each of its arguments has `u` or `v` as an `ovars` term
(where `P` is the two-point set `{u,v}`). -/
theorem min_gate_arg_var {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    {u v : Fin n} {k : Fin gc} (hk : (p.lines k).op = GateOp.and)
    (hmin : ∀ j : Fin gc, (p.lines j).op = GateOp.and →
      pval p (Wire.gate j) (bIndicator ({u, v} : Finset (Fin n))) = true → k.val ≤ j.val)
    (htrue : pval p (Wire.gate k) (bIndicator ({u, v} : Finset (Fin n))) = true)
    (t : Fin 2) :
    u ∈ ovars p (argW p k t) ∨ v ∈ ovars p (argW p k t) := by
  have hpv : pval p (argW p k t) (bIndicator ({u, v} : Finset (Fin n))) = true := by
    have h := htrue
    rw [pval_gate_and p k hk, Bool.and_eq_true] at h
    fin_cases t
    · simpa using h.1
    · simpa using h.2
  obtain ⟨L, hL, hval⟩ := (expand p (argW p k t) _).mp hpv
  rcases L with w | m
  · have hw : bIndicator ({u, v} : Finset (Fin n)) w = true := hval
    rw [bIndicator_apply, decide_eq_true_eq] at hw
    rcases Finset.mem_insert.mp hw with e | e
    · left; rw [← e]; exact (mem_ovars p (argW p k t) w).mpr hL
    · right; rw [Finset.mem_singleton] at e; rw [← e]; exact (mem_ovars p (argW p k t) w).mpr hL
  · exfalso
    have hand : (p.lines m).op = GateOp.and := oleaves_inr_is_and p (argW p k t) m hL
    have hlt : m.val < wIdx (argW p k t) := oleaves_inr_lt p (argW p k t) m hL
    have hle : wIdx (argW p k t) ≤ k.val := by
      fin_cases t
      · simpa [argW_zero] using wIdx_arg0_le p k
      · simpa [argW_one] using wIdx_arg1_le p k
    have hmtrue : pval p (Wire.gate m) (bIndicator ({u, v} : Finset (Fin n))) = true := hval
    have hminm := hmin m hand hmtrue
    -- argW p k t must be a gate g (an input has only inl leaves)
    cases harg : argW p k t with
    | input j => rw [harg, oleaves_input] at hL; simp at hL
    | gate g =>
      rw [harg] at hlt hle
      simp only [wIdx] at hlt hle
      omega

/-- The set of slot-unique variables. -/
noncomputable def unitVars {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => (slotOcc p j).card = 1)

/-- **Part (iv), counting form.**  For `n ≥ 3`, at most one variable is slot-unique. -/
theorem descend_opposite {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    {x₁ x₂ : Fin n} (hx : x₁ ≠ x₂)
    (hu1 : (slotOcc p x₁).card = 1) (hu2 : (slotOcc p x₂).card = 1) :
    ∀ (l : Fin gc), (p.lines l).op = GateOp.and →
      pval p (Wire.gate l) (bIndicator ({x₁, x₂} : Finset (Fin n))) = true →
      ∃ i : Fin gc, (p.lines i).op = GateOp.and ∧
        ((x₁ ∈ ovars p (argW p i 0) ∧ x₂ ∈ ovars p (argW p i 1)) ∨
        (x₁ ∈ ovars p (argW p i 1) ∧ x₂ ∈ ovars p (argW p i 0))) := by
  intro l
  induction l using (measure (fun l : Fin gc => l.val)).wf.induction with
  | _ l ih =>
    intro hand hl
    have hpv : ∀ k : Fin 2, pval p (argW p l k) (bIndicator ({x₁, x₂} : Finset (Fin n))) = true := by
      intro k; have h := hl
      rw [pval_gate_and p l hand, Bool.and_eq_true] at h
      fin_cases k
      · simpa using h.1
      · simpa using h.2
    have key : ∀ k : Fin 2,
        (∃ v ∈ ({x₁, x₂} : Finset (Fin n)), v ∈ ovars p (argW p l k)) ∨
        (∃ m : Fin gc, m.val < l.val ∧ (p.lines m).op = GateOp.and ∧
           pval p (Wire.gate m) (bIndicator ({x₁, x₂} : Finset (Fin n))) = true) := by
      intro k
      obtain ⟨L, hL, hval⟩ := (expand p (argW p l k) _).mp (hpv k)
      rcases L with v | m
      · left
        have hv : bIndicator ({x₁, x₂} : Finset (Fin n)) v = true := hval
        rw [bIndicator_apply, decide_eq_true_eq] at hv
        exact ⟨v, hv, (mem_ovars p (argW p l k) v).mpr hL⟩
      · right
        have hlt : m.val < wIdx (argW p l k) := oleaves_inr_lt p (argW p l k) m hL
        have hle : wIdx (argW p l k) ≤ l.val := by
          fin_cases k
          · simpa using wIdx_arg0_le p l
          · simpa using wIdx_arg1_le p l
        exact ⟨m, by omega, oleaves_inr_is_and p (argW p l k) m hL, hval⟩
    rcases key 0 with ⟨v0, hv0, hm0⟩ | ⟨m0, hlt0, hand0, hu0⟩
    · rcases key 1 with ⟨v1, hv1, hm1⟩ | ⟨m1, hlt1, hand1, hu1'⟩
      · rcases (show v0 = x₁ ∨ v0 = x₂ by simpa [Finset.mem_insert, Finset.mem_singleton] using hv0) with e0 | e0
        · have hm0' : x₁ ∈ ovars p (argW p l 0) := by rw [← e0]; exact hm0
          rcases (show v1 = x₁ ∨ v1 = x₂ by simpa [Finset.mem_insert, Finset.mem_singleton] using hv1) with e1 | e1
          · have hm1' : x₁ ∈ ovars p (argW p l 1) := by rw [← e1]; exact hm1
            exact absurd (⟨⟨hand, hm0'⟩, ⟨hand, hm1'⟩⟩ : slotHas p x₁ ⟨l,0⟩ ∧ slotHas p x₁ ⟨l,1⟩)
              (fun ⟨s0, s1⟩ => two_slots_contra p x₁ l (by decide) hu1 s0 s1)
          · have hm1' : x₂ ∈ ovars p (argW p l 1) := by rw [← e1]; exact hm1
            exact ⟨l, hand, Or.inl ⟨hm0', hm1'⟩⟩
        · have hm0' : x₂ ∈ ovars p (argW p l 0) := by rw [← e0]; exact hm0
          rcases (show v1 = x₁ ∨ v1 = x₂ by simpa [Finset.mem_insert, Finset.mem_singleton] using hv1) with e1 | e1
          · have hm1' : x₁ ∈ ovars p (argW p l 1) := by rw [← e1]; exact hm1
            exact ⟨l, hand, Or.inr ⟨hm1', hm0'⟩⟩
          · have hm1' : x₂ ∈ ovars p (argW p l 1) := by rw [← e1]; exact hm1
            exact absurd (⟨⟨hand, hm0'⟩, ⟨hand, hm1'⟩⟩ : slotHas p x₂ ⟨l,0⟩ ∧ slotHas p x₂ ⟨l,1⟩)
              (fun ⟨s0, s1⟩ => two_slots_contra p x₂ l (by decide) hu2 s0 s1)
      · exact ih m1 hlt1 hand1 hu1'
    · exact ih m0 hlt0 hand0 hu0

theorem indep_below {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (x₁ : Fin n) (B : ℕ)
    (hH : ∀ (k : Fin gc), k.val < B → (p.lines k).op = GateOp.and →
      ∀ t : Fin 2, x₁ ∉ ovars p (argW p k t)) :
    ∀ (w : Wire n gc), (∀ m : Fin gc, Sum.inr m ∈ oleaves p w → m.val < B) →
      x₁ ∉ ovars p w →
      ∀ x y : Fin n → Bool, (∀ g : Fin n, g ≠ x₁ → x g = y g) → pval p w x = pval p w y := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro hle hnot x y hag
    cases w with
    | input j =>
      have hj : j ≠ x₁ := by
        intro h; exact hnot (by rw [ovars_input, h]; exact Finset.mem_singleton_self _)
      simp only [pval_input]; exact hag j hj
    | gate g =>
      rw [oleaves_gate] at hle
      by_cases hor : isOrG (p.lines g).op = true
      · rw [ite_eq_left hor] at hle
        rw [pval_gate_or p g ((isOrG_iff _).mp hor), pval_gate_or p g ((isOrG_iff _).mp hor)]
        have hle0 : ∀ m, Sum.inr m ∈ oleaves p (arg0 p g) → m.val < B :=
          fun m hm => hle m (Finset.mem_union_left _ hm)
        have hle1 : ∀ m, Sum.inr m ∈ oleaves p (arg1 p g) → m.val < B :=
          fun m hm => hle m (Finset.mem_union_right _ hm)
        have hn0 : x₁ ∉ ovars p (arg0 p g) := fun h =>
          hnot (by rw [ovars_gate_or p g ((isOrG_iff _).mp hor)]; exact Finset.mem_union_left _ h)
        have hn1 : x₁ ∉ ovars p (arg1 p g) := fun h =>
          hnot (by rw [ovars_gate_or p g ((isOrG_iff _).mp hor)]; exact Finset.mem_union_right _ h)
        rw [ih (arg0 p g) (wIdx_arg0_lt p g) hle0 hn0 x y hag,
            ih (arg1 p g) (wIdx_arg1_lt p g) hle1 hn1 x y hag]
      · rw [ite_eq_right hor] at hle
        rw [pval_gate_and p g (isOrG_false _ hor), pval_gate_and p g (isOrG_false _ hor)]
        have hg : g.val < B := by
          have := hle g (Finset.mem_singleton_self _); simpa using this
        have hleA : ∀ m, Sum.inr m ∈ oleaves p (arg0 p g) → m.val < B := by
          intro m hm
          have h1 := oleaves_inr_lt p (arg0 p g) m hm
          have h2 := wIdx_arg0_le p g
          simp only [wIdx] at h1 h2; omega
        have hleB : ∀ m, Sum.inr m ∈ oleaves p (arg1 p g) → m.val < B := by
          intro m hm
          have h1 := oleaves_inr_lt p (arg1 p g) m hm
          have h2 := wIdx_arg1_le p g
          simp only [wIdx] at h1 h2; omega
        have hnA : x₁ ∉ ovars p (arg0 p g) := by
          have := hH g hg (isOrG_false _ hor) 0; simpa using this
        have hnB : x₁ ∉ ovars p (arg1 p g) := by
          have := hH g hg (isOrG_false _ hor) 1; simpa using this
        rw [ih (arg0 p g) (wIdx_arg0_lt p g) hleA hnA x y hag,
            ih (arg1 p g) (wIdx_arg1_lt p g) hleB hnB x y hag]

theorem change_witness {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    {x₁ x₃ : Fin n} (h13 : x₁ ≠ x₃) :
    ∀ (w : Wire n gc),
      pval p w (bIndicator ({x₁, x₃} : Finset (Fin n))) = true →
      pval p w (bIndicator ({x₃} : Finset (Fin n))) = false →
      x₁ ∉ ovars p w →
      ∃ i : Fin gc, i.val < wIdx w ∧ (p.lines i).op = GateOp.and ∧
        pval p (Wire.gate i) (bIndicator ({x₁, x₃} : Finset (Fin n))) = true ∧
        pval p (Wire.gate i) (bIndicator ({x₃} : Finset (Fin n))) = false ∧
        (x₁ ∈ ovars p (argW p i 0) ∨ x₁ ∈ ovars p (argW p i 1)) := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro h2 h3 hx
    cases w with
    | input j =>
      have hj : bIndicator ({x₁, x₃} : Finset (Fin n)) j = true := h2
      rw [bIndicator_apply, decide_eq_true_eq] at hj
      rcases Finset.mem_insert.mp hj with e | hj
      · rw [← e, ovars_input] at hx; exact absurd (Finset.mem_singleton_self _) hx
      · rw [Finset.mem_singleton] at hj
        rw [← hj, pval_input] at h3; simp at h3
    | gate g =>
      by_cases hor : isOrG (p.lines g).op = true
      · rw [pval_gate_or p g ((isOrG_iff _).mp hor)] at h2 h3
        rw [Bool.or_eq_true] at h2; rw [Bool.or_eq_false_iff] at h3
        obtain ⟨h30, h31⟩ := h3
        have hx0 : x₁ ∉ ovars p (arg0 p g) := fun h =>
          hx (by rw [ovars_gate_or p g ((isOrG_iff _).mp hor)]; exact Finset.mem_union_left _ h)
        have hx1 : x₁ ∉ ovars p (arg1 p g) := fun h =>
          hx (by rw [ovars_gate_or p g ((isOrG_iff _).mp hor)]; exact Finset.mem_union_right _ h)
        rcases h2 with h20 | h21
        · obtain ⟨i, hlt, hand, hi2, hi3, hiarg⟩ := ih (arg0 p g) (wIdx_arg0_lt p g) h20 h30 hx0
          exact ⟨i, by have := wIdx_arg0_le p g; simp only [wIdx] at hlt this ⊢; omega, hand, hi2, hi3, hiarg⟩
        · obtain ⟨i, hlt, hand, hi2, hi3, hiarg⟩ := ih (arg1 p g) (wIdx_arg1_lt p g) h21 h31 hx1
          exact ⟨i, by have := wIdx_arg1_le p g; simp only [wIdx] at hlt this ⊢; omega, hand, hi2, hi3, hiarg⟩
      · rw [pval_gate_and p g (isOrG_false _ hor)] at h2 h3
        rw [Bool.and_eq_true] at h2
        obtain ⟨h20, h21⟩ := h2
        have hsome : pval p (arg0 p g) (bIndicator ({x₃} : Finset (Fin n))) = false ∨
            pval p (arg1 p g) (bIndicator ({x₃} : Finset (Fin n))) = false := by
          rcases hA : pval p (arg0 p g) (bIndicator ({x₃} : Finset (Fin n))) with _ | _
          · exact Or.inl rfl
          · rcases hB : pval p (arg1 p g) (bIndicator ({x₃} : Finset (Fin n))) with _ | _
            · exact Or.inr rfl
            · rw [hA, hB] at h3; simp at h3
        rcases hsome with hb0 | hb1
        · by_cases hmem : x₁ ∈ ovars p (arg0 p g)
          · exact ⟨g, by simp only [wIdx]; omega, isOrG_false _ hor,
              by rw [pval_gate_and p g (isOrG_false _ hor), Bool.and_eq_true]; exact ⟨h20, h21⟩,
              by rw [pval_gate_and p g (isOrG_false _ hor), Bool.and_eq_false_iff]; exact Or.inl hb0,
              Or.inl hmem⟩
          · obtain ⟨i, hlt, hand, hi2, hi3, hiarg⟩ := ih (arg0 p g) (wIdx_arg0_lt p g) h20 hb0 hmem
            exact ⟨i, by have := wIdx_arg0_le p g; simp only [wIdx] at hlt this ⊢; omega, hand, hi2, hi3, hiarg⟩
        · by_cases hmem : x₁ ∈ ovars p (arg1 p g)
          · exact ⟨g, by simp only [wIdx]; omega, isOrG_false _ hor,
              by rw [pval_gate_and p g (isOrG_false _ hor), Bool.and_eq_true]; exact ⟨h20, h21⟩,
              by rw [pval_gate_and p g (isOrG_false _ hor), Bool.and_eq_false_iff]; exact Or.inr hb1,
              Or.inr hmem⟩
          · obtain ⟨i, hlt, hand, hi2, hi3, hiarg⟩ := ih (arg1 p g) (wIdx_arg1_lt p g) h21 hb1 hmem
            exact ⟨i, by have := wIdx_arg1_le p g; simp only [wIdx] at hlt this ⊢; omega, hand, hi2, hi3, hiarg⟩

/-- slot-uniqueness: an AND gate whose argument contains `x₁` must be the unique gate `i`. -/
theorem gate_eq_of_mem {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) {x₁ : Fin n}
    (hu1 : (slotOcc p x₁).card = 1) {i : Fin gc} {a : Fin 2} (hs : slotHas p x₁ ⟨i, a⟩)
    {k : Fin gc} (hand : (p.lines k).op = GateOp.and) {t : Fin 2}
    (hmem : x₁ ∈ ovars p (argW p k t)) : k = i := by
  have hs' : slotHas p x₁ ⟨k, t⟩ := ⟨hand, hmem⟩
  exact (congrArg Prod.fst (eq_unique_slot p hu1 hs hs')).symm

/-- **Faithful part (iv), step 2 (`n ≥ 3`).**  No two distinct variables are slot-unique. -/
theorem no_two_unit_faithful {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn3 : 3 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (hu1 : (slotOcc p j₁).card = 1) (hu2 : (slotOcc p j₂).card = 1) : False := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hov : ovars p o = ∅ := ovars_output_empty p o hn2 hcomp
  have hout : pval p o (bIndicator ({j₁, j₂} : Finset (Fin n))) = true := by
    rw [hcomp, threshold_two_two j₁ j₂ hne]
  obtain ⟨m, hmL, hum⟩ : ∃ m : Fin gc, Sum.inr m ∈ oleaves p o ∧
      pval p (Wire.gate m) (bIndicator ({j₁, j₂} : Finset (Fin n))) = true := by
    rw [expand] at hout
    obtain ⟨L, hL, hval⟩ := hout
    rcases L with t | m
    · exfalso
      have : t ∈ ovars p o := (mem_ovars p o t).mpr hL
      rw [hov] at this; exact absurd this (by simp)
    · exact ⟨m, hL, hval⟩
  have handm : (p.lines m).op = GateOp.and := oleaves_inr_is_and p o m hmL
  obtain ⟨i, handi, hi⟩ := descend_opposite p hne hu1 hu2 m handm hum
  -- get j₃ ∉ {j₁,j₂}
  obtain ⟨j₃, hj3a, hj3b⟩ : ∃ j₃ : Fin n, j₃ ≠ j₁ ∧ j₃ ≠ j₂ := by
    have hlt : ({j₁, j₂} : Finset (Fin n)).card < Fintype.card (Fin n) := by
      rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton, Fintype.card_fin]
      omega
    obtain ⟨j₃, _, hj3⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_insert, Finset.mem_singleton] at hj3
    push_neg at hj3; exact ⟨j₃, hj3.1, hj3.2⟩
  have hj13 : j₁ ≠ j₃ := hj3a.symm
  have hj23 : j₂ ≠ j₃ := hj3b.symm
  have hout3 : pval p o (bIndicator ({j₃} : Finset (Fin n))) = false := by
    rw [hcomp, threshold_two_one hn2 j₃]
  have hout13 : pval p o (bIndicator ({j₁, j₃} : Finset (Fin n))) = true := by
    rw [hcomp, threshold_two_two j₁ j₃ hj13]
  have hout23 : pval p o (bIndicator ({j₂, j₃} : Finset (Fin n))) = true := by
    rw [hcomp, threshold_two_two j₂ j₃ hj23]
  -- witnesses below o
  obtain ⟨i₁, hlt1, hand1, hi12, hi13f, hi1arg⟩ :=
    change_witness p hj13 o hout13 hout3 (by rw [hov]; exact Finset.notMem_empty _)
  obtain ⟨i₂, hlt2, hand2, hi22, hi23f, hi2arg⟩ :=
    change_witness p hj23 o hout23 hout3 (by rw [hov]; exact Finset.notMem_empty _)
  -- case split on which arg holds which
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- j₁ ∈ arg0 i, j₂ ∈ arg1 i
    have hs1 : slotHas p j₁ ⟨i, 0⟩ := ⟨handi, h1⟩
    have hs2 : slotHas p j₂ ⟨i, 1⟩ := ⟨handi, h2⟩
    have hi₁ : i₁ = i := by
      rcases hi1arg with hh | hh
      · exact gate_eq_of_mem p hu1 hs1 hand1 hh
      · exact gate_eq_of_mem p hu1 hs1 hand1 hh
    have hi₂ : i₂ = i := by
      rcases hi2arg with hh | hh
      · exact gate_eq_of_mem p hu2 hs2 hand2 hh
      · exact gate_eq_of_mem p hu2 hs2 hand2 hh
    rw [hi₁] at hi12 hi13f
    rw [hi₂] at hi22 hi23f
    -- j₁ ∉ arg1 i, j₂ ∉ arg0 i
    have hj1not1 : j₁ ∉ ovars p (argW p i 1) := by
      intro h
      have hs' : slotHas p j₁ ⟨i, 1⟩ := ⟨handi, h⟩
      have he := eq_unique_slot p hu1 hs1 hs'
      exact absurd (congrArg Prod.snd he) (by simp)
    have hj2not0 : j₂ ∉ ovars p (argW p i 0) := by
      intro h
      have hs' : slotHas p j₂ ⟨i, 0⟩ := ⟨handi, h⟩
      have he := eq_unique_slot p hu2 hs2 hs'
      exact absurd (congrArg Prod.snd he) (by simp)
    -- hH for j₁ and j₂ at B = i.val
    have hH1 : ∀ (k : Fin gc), k.val < i.val → (p.lines k).op = GateOp.and →
        ∀ t : Fin 2, j₁ ∉ ovars p (argW p k t) := by
      intro k hk handk t hmem
      have := gate_eq_of_mem p hu1 hs1 handk hmem
      omega
    have hH2 : ∀ (k : Fin gc), k.val < i.val → (p.lines k).op = GateOp.and →
        ∀ t : Fin 2, j₂ ∉ ovars p (argW p k t) := by
      intro k hk handk t hmem
      have := gate_eq_of_mem p hu2 hs2 handk hmem
      omega
    -- AND-leaves of arg1 and arg0 are < i.val
    have hle1 : ∀ mm : Fin gc, Sum.inr mm ∈ oleaves p (argW p i 1) → mm.val < i.val := by
      intro mm hm
      have h1' := oleaves_inr_lt p (argW p i 1) mm hm
      have h2' := wIdx_arg1_le p i
      rw [argW_one] at h1'
      simp only [wIdx] at h1' h2' ⊢; omega
    have hle0 : ∀ mm : Fin gc, Sum.inr mm ∈ oleaves p (argW p i 0) → mm.val < i.val := by
      intro mm hm
      have h1' := oleaves_inr_lt p (argW p i 0) mm hm
      have h2' := wIdx_arg0_le p i
      rw [argW_zero] at h1'
      simp only [wIdx] at h1' h2' ⊢; omega
    -- independence
    have hag1 : ∀ g : Fin n, g ≠ j₁ →
        bIndicator ({j₁, j₃} : Finset (Fin n)) g = bIndicator ({j₃} : Finset (Fin n)) g :=
      fun g hg => ind_agree hg
    have hag2 : ∀ g : Fin n, g ≠ j₂ →
        bIndicator ({j₂, j₃} : Finset (Fin n)) g = bIndicator ({j₃} : Finset (Fin n)) g :=
      fun g hg => ind_agree hg
    have hind1 := indep_below p j₁ i.val hH1 (argW p i 1) hle1 hj1not1
      (bIndicator ({j₁, j₃} : Finset (Fin n))) (bIndicator ({j₃} : Finset (Fin n))) hag1
    have hind0 := indep_below p j₂ i.val hH2 (argW p i 0) hle0 hj2not0
      (bIndicator ({j₂, j₃} : Finset (Fin n))) (bIndicator ({j₃} : Finset (Fin n))) hag2
    -- decompose u_i true at the two points
    have hu1' : pval p (argW p i 0) (bIndicator ({j₁, j₃} : Finset (Fin n))) = true ∧
        pval p (argW p i 1) (bIndicator ({j₁, j₃} : Finset (Fin n))) = true := by
      have h := hi12
      rw [pval_gate_and p i handi, Bool.and_eq_true] at h
      exact ⟨by rw [argW_zero]; exact h.1, by rw [argW_one]; exact h.2⟩
    have hu2' : pval p (argW p i 0) (bIndicator ({j₂, j₃} : Finset (Fin n))) = true ∧
        pval p (argW p i 1) (bIndicator ({j₂, j₃} : Finset (Fin n))) = true := by
      have h := hi22
      rw [pval_gate_and p i handi, Bool.and_eq_true] at h
      exact ⟨by rw [argW_zero]; exact h.1, by rw [argW_one]; exact h.2⟩
    -- arg1 true at {j₃}, arg0 true at {j₃}
    have ha1 : pval p (argW p i 1) (bIndicator ({j₃} : Finset (Fin n))) = true := by
      rw [← hind1]; exact hu1'.2
    have ha0 : pval p (argW p i 0) (bIndicator ({j₃} : Finset (Fin n))) = true := by
      rw [← hind0]; exact hu2'.1
    -- u_i true at {j₃}
    have hum3 : pval p (Wire.gate i) (bIndicator ({j₃} : Finset (Fin n))) = true := by
      rw [pval_gate_and p i handi, Bool.and_eq_true]
      exact ⟨by rw [argW_zero] at ha0; exact ha0, by rw [argW_one] at ha1; exact ha1⟩
    rw [hi13f] at hum3; exact absurd hum3 (by simp)
  · -- j₁ ∈ arg1 i, j₂ ∈ arg0 i
    have hs1 : slotHas p j₁ ⟨i, 1⟩ := ⟨handi, h1⟩
    have hs2 : slotHas p j₂ ⟨i, 0⟩ := ⟨handi, h2⟩
    have hi₁ : i₁ = i := by
      rcases hi1arg with hh | hh
      · exact gate_eq_of_mem p hu1 hs1 hand1 hh
      · exact gate_eq_of_mem p hu1 hs1 hand1 hh
    have hi₂ : i₂ = i := by
      rcases hi2arg with hh | hh
      · exact gate_eq_of_mem p hu2 hs2 hand2 hh
      · exact gate_eq_of_mem p hu2 hs2 hand2 hh
    rw [hi₁] at hi12 hi13f
    rw [hi₂] at hi22 hi23f
    have hj1not0 : j₁ ∉ ovars p (argW p i 0) := by
      intro h
      have hs' : slotHas p j₁ ⟨i, 0⟩ := ⟨handi, h⟩
      have he := eq_unique_slot p hu1 hs1 hs'
      exact absurd (congrArg Prod.snd he) (by simp)
    have hj2not1 : j₂ ∉ ovars p (argW p i 1) := by
      intro h
      have hs' : slotHas p j₂ ⟨i, 1⟩ := ⟨handi, h⟩
      have he := eq_unique_slot p hu2 hs2 hs'
      exact absurd (congrArg Prod.snd he) (by simp)
    have hH1 : ∀ (k : Fin gc), k.val < i.val → (p.lines k).op = GateOp.and →
        ∀ t : Fin 2, j₁ ∉ ovars p (argW p k t) := by
      intro k hk handk t hmem
      have := gate_eq_of_mem p hu1 hs1 handk hmem
      omega
    have hH2 : ∀ (k : Fin gc), k.val < i.val → (p.lines k).op = GateOp.and →
        ∀ t : Fin 2, j₂ ∉ ovars p (argW p k t) := by
      intro k hk handk t hmem
      have := gate_eq_of_mem p hu2 hs2 handk hmem
      omega
    have hle0 : ∀ mm : Fin gc, Sum.inr mm ∈ oleaves p (argW p i 0) → mm.val < i.val := by
      intro mm hm
      have h1' := oleaves_inr_lt p (argW p i 0) mm hm
      have h2' := wIdx_arg0_le p i
      rw [argW_zero] at h1'
      simp only [wIdx] at h1' h2' ⊢; omega
    have hle1 : ∀ mm : Fin gc, Sum.inr mm ∈ oleaves p (argW p i 1) → mm.val < i.val := by
      intro mm hm
      have h1' := oleaves_inr_lt p (argW p i 1) mm hm
      have h2' := wIdx_arg1_le p i
      rw [argW_one] at h1'
      simp only [wIdx] at h1' h2' ⊢; omega
    have hag1 : ∀ g : Fin n, g ≠ j₁ →
        bIndicator ({j₁, j₃} : Finset (Fin n)) g = bIndicator ({j₃} : Finset (Fin n)) g :=
      fun g hg => ind_agree hg
    have hag2 : ∀ g : Fin n, g ≠ j₂ →
        bIndicator ({j₂, j₃} : Finset (Fin n)) g = bIndicator ({j₃} : Finset (Fin n)) g :=
      fun g hg => ind_agree hg
    have hind0 := indep_below p j₁ i.val hH1 (argW p i 0) hle0 hj1not0
      (bIndicator ({j₁, j₃} : Finset (Fin n))) (bIndicator ({j₃} : Finset (Fin n))) hag1
    have hind1 := indep_below p j₂ i.val hH2 (argW p i 1) hle1 hj2not1
      (bIndicator ({j₂, j₃} : Finset (Fin n))) (bIndicator ({j₃} : Finset (Fin n))) hag2
    have hu1' : pval p (argW p i 0) (bIndicator ({j₁, j₃} : Finset (Fin n))) = true ∧
        pval p (argW p i 1) (bIndicator ({j₁, j₃} : Finset (Fin n))) = true := by
      have h := hi12
      rw [pval_gate_and p i handi, Bool.and_eq_true] at h
      exact ⟨by rw [argW_zero]; exact h.1, by rw [argW_one]; exact h.2⟩
    have hu2' : pval p (argW p i 0) (bIndicator ({j₂, j₃} : Finset (Fin n))) = true ∧
        pval p (argW p i 1) (bIndicator ({j₂, j₃} : Finset (Fin n))) = true := by
      have h := hi22
      rw [pval_gate_and p i handi, Bool.and_eq_true] at h
      exact ⟨by rw [argW_zero]; exact h.1, by rw [argW_one]; exact h.2⟩
    have ha0 : pval p (argW p i 0) (bIndicator ({j₃} : Finset (Fin n))) = true := by
      rw [← hind0]; exact hu1'.1
    have ha1 : pval p (argW p i 1) (bIndicator ({j₃} : Finset (Fin n))) = true := by
      rw [← hind1]; exact hu2'.2
    have hum3 : pval p (Wire.gate i) (bIndicator ({j₃} : Finset (Fin n))) = true := by
      rw [pval_gate_and p i handi, Bool.and_eq_true]
      exact ⟨by rw [argW_zero] at ha0; exact ha0, by rw [argW_one] at ha1; exact ha1⟩
    rw [hi13f] at hum3; exact absurd hum3 (by simp)

theorem unitVars_card_le_one {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn3 : 3 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) :
    (unitVars p).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro j₁ hj₁ j₂ hj₂
  simp only [unitVars, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
  by_contra hne
  exact no_two_unit_faithful p o hn3 hcomp hne hj₁ hj₂



/-- **Correspondence with the paper's matrix `Aᵀ`.**  In the paper the rows of `Aᵀ` are the input
variables and the row of `x_j` has a `1` exactly in the columns `(i, α)` with `x_j` a term of the
sum `g_{i,α}` on the inputs of the `∧`-gates.  Thus the *weight* of row `j` of `Aᵀ` is precisely
`(slotOcc p j).card`, and the weight-`1` rows are exactly `unitVars p`.  Hence `unitVars_card_le_one`
is literally the paper's conclusion "the matrix `Aᵀ` cannot contain two rows of weight `1`". -/
theorem unitVars_eq_weight_one {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n) :
    j ∈ unitVars p ↔ (slotOcc p j).card = 1 := by
  classical
  simp [unitVars]


/-- The **slot matrix** `Aᵀ` of the paper. -/
noncomputable def slotMat {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Lin.BMat n (gc * 2) := by
  classical
  exact fun j sl => if slotHas p j ((finProdFinEquiv (m := gc) (n := 2)).symm sl) then true else false

theorem slotMat_true_iff {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n)
    (sl : Fin (gc * 2)) :
    slotMat p j sl = true ↔ slotHas p j ((finProdFinEquiv (m := gc) (n := 2)).symm sl) := by
  classical
  unfold slotMat
  by_cases h : slotHas p j ((finProdFinEquiv (m := gc) (n := 2)).symm sl)
  · simp only [h, if_true]
  · simp only [h, if_false]; simp

theorem rowSupport_slotMat {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n) :
    Lin.rowSupport (slotMat p) j
      = (slotOcc p j).map (finProdFinEquiv (m := gc) (n := 2)).toEmbedding := by
  classical
  ext sl
  rw [Lin.mem_rowSupport, slotMat_true_iff, Finset.mem_map]
  constructor
  · intro h
    refine ⟨(finProdFinEquiv (m := gc) (n := 2)).symm sl, (mem_slotOcc p j _).mpr h, ?_⟩
    exact (finProdFinEquiv (m := gc) (n := 2)).apply_symm_apply sl
  · rintro ⟨s, hs, hmap⟩
    rw [← hmap]
    show slotHas p j ((finProdFinEquiv (m := gc) (n := 2)).symm (finProdFinEquiv s))
    rw [Equiv.symm_apply_apply]
    exact (mem_slotOcc p j s).mp hs

/-- The weight-`1` rows of the slot matrix are exactly the slot-unique variables. -/
theorem lightRows_slotMat {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Lin.Circuit.lightRows (slotMat p) = unitVars p := by
  classical
  ext j
  rw [Lin.Circuit.mem_lightRows, unitVars_eq_weight_one, rowSupport_slotMat, Finset.card_map]

/-- **Part (iv) in matrix form.**  In the regime `3 ≤ n`, the matrix `Aᵀ` of `∧`-gate argument sums
has at most one row of weight `1`. -/
theorem lightRows_slotMat_card_le_one {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn3 : 3 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) :
    (Lin.Circuit.lightRows (slotMat p)).card ≤ 1 := by
  rw [lightRows_slotMat]
  exact unitVars_card_le_one p o hn3 hcomp

theorem slotMat_rows_incomparable {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) :
    Lin.RowsIncomparable (slotMat p) := by
  classical
  intro j j' hne hle
  apply hne
  apply cols_incomparable p o hn hcomp j j'
  intro m a ham hand hja
  -- need j' ∈ ovars p a.  Use hle at the slot column of the gate m and argument index of a.
  -- find k with a = argW p m k
  have hmem : (j ∈ ovars p a) := hja
  -- show slotHas p j ⟨m, k⟩ for the right k, then derive slotHas p j' ⟨m,k⟩ from hle
  cases ham with
  | inl h0 =>
    subst h0
    -- a = arg0 p m = argW p m 0
    have hs : slotMat p j ((finProdFinEquiv (m := gc) (n := 2)) ⟨m, 0⟩) = true := by
      rw [slotMat_true_iff]
      simp only [Equiv.symm_apply_apply]
      exact ⟨hand, by rw [argW_zero]; exact hja⟩
    have hs' : slotMat p j' ((finProdFinEquiv (m := gc) (n := 2)) ⟨m, 0⟩) = true := by
      have : slotMat p j ((finProdFinEquiv (m := gc) (n := 2)) ⟨m, 0⟩)
          ≤ slotMat p j' ((finProdFinEquiv (m := gc) (n := 2)) ⟨m, 0⟩) := hle _
      rw [hs] at this; exact bool_le_true this
    rw [slotMat_true_iff] at hs'
    simp only [Equiv.symm_apply_apply] at hs'
    simpa [argW_zero] using hs'.2
  | inr h1 =>
    subst h1
    have hs : slotMat p j ((finProdFinEquiv (m := gc) (n := 2)) ⟨m, 1⟩) = true := by
      rw [slotMat_true_iff]
      simp only [Equiv.symm_apply_apply]
      exact ⟨hand, by rw [argW_one]; exact hja⟩
    have hs' : slotMat p j' ((finProdFinEquiv (m := gc) (n := 2)) ⟨m, 1⟩) = true := by
      have : slotMat p j ((finProdFinEquiv (m := gc) (n := 2)) ⟨m, 1⟩)
          ≤ slotMat p j' ((finProdFinEquiv (m := gc) (n := 2)) ⟨m, 1⟩) := hle _
      rw [hs] at this; exact bool_le_true this
    rw [slotMat_true_iff] at hs'
    simp only [Equiv.symm_apply_apply] at hs'
    simpa [argW_one] using hs'.2


end Extract

namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting
variable {nc nr : ℕ}

def lightCols (A : BMat nr nc) : Finset (Fin nc) :=
  Finset.univ.filter (fun j => (Finset.univ.filter (fun i => A i j = true)).card = 1)

theorem unitColumns_subset_lightCols (hinc : RowsIncomparable A) :
    unitColumns A ⊆ lightCols A := by
  classical
  intro j hj
  rw [unitColumns, Finset.mem_biUnion] at hj
  obtain ⟨i, hi, hji⟩ := hj
  rw [mem_lightRows A i] at hi
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hi
  rw [hc, Finset.mem_singleton] at hji
  have hcj : rowSupport A i = {j} := by rw [hc, hji]
  have hcol : (Finset.univ.filter (fun i' => A i' j = true)) = {i} := by
    ext i'
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      by_contra hne
      have := unit_column_private hinc hcj i' hne
      rw [this] at h
      exact absurd h (by simp)
    · rintro (hii : i' = i)
      subst hii
      refine ⟨Finset.mem_univ _, ?_⟩
      exact (mem_rowSupport A i' j).mp (by rw [hcj]; exact Finset.mem_singleton_self j)
  rw [lightCols, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by rw [hcol]; simp⟩

theorem lightRows_card_le_lightCols (hinc : RowsIncomparable A) :
    (lightRows A).card ≤ (lightCols A).card := by
  rw [← unitColumns_card hinc]
  exact Finset.card_le_card (unitColumns_subset_lightCols hinc)

end Counting
end Circuit
end Lin

namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting
variable {nc nr : ℕ}

/-- `lightCols A = lightRows Aᵀ`. -/
theorem lightCols_eq_lightRows_transpose (A : BMat nr nc) :
    lightCols A = lightRows (fun j i => A i j) := by
  classical
  ext j
  simp only [lightCols, mem_lightRows, Finset.mem_filter, Finset.mem_univ, true_and, rowSupport]

end Counting
end Circuit
end Lin
end ThreshMon


/-!
# Part (v) of the proof of Theorem 2: bounding `p`, `r` in the matrix `Aᵀ`

Paragraph (v) of Sergeev's proof of Theorem 2 bounds, for the matrix `Aᵀ` of the `∧`-gate argument
sums, the number `p` of weight-`2` rows and the parameter `r` (the largest number of rows of the form
`σ ∨ e₁, …, σ ∨ e_r` sharing a common part `σ`).  The two counting conclusions used at step (vi) are

* `p ≤ 2L − q`  (`q` = number of weight-`1` rows = `lightRows`), and
* `r ≤ L`  (and `r ≤ 2` when `|σ| = 1`).

The **pure combinatorial core** of the first is formalised here, with no reference to `T_n^2`:

* `weight2Rows_card_le_active`: if all `1`s of `A` lie in a column set `S`, every column of `S` is
  incident to at most two weight-`2` rows, and `A` has incomparable rows, then
  `p ≤ |S| − q`.  Applied with `S` the `∧`-slot columns (of size `2L`), this is `p ≤ 2L − q`.

The T₂-semantic input (`every ∧-slot column is incident to at most two weight-2 rows`, and the
`r`-bounds) is isolated as an explicit hypothesis in the assembly; see `ThreshMon.PartV`.

## Main results

* `weight2Rows`, `mem_weight2Rows`: rows of weight exactly two;
* `sum_incid`: double counting `Σ_j #(weight-2 rows with a 1 in column j) = 2 p`;
* `light_col_no_weight2`: a light row's unit column is private, so no weight-2 row meets it;
* `weight2Rows_card_le`: `p ≤ #columns − q` from the per-column `≤ 2` hypothesis;
* `weight2Rows_card_le_active`: the active-column-set refinement `p ≤ |S| − q`.
-/

open Cslib.Circuits
namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting

variable {nc nr : ℕ}

/-- Rows of weight exactly two. -/
def weight2Rows (A : BMat nr nc) : Finset (Fin nr) :=
  Finset.univ.filter (fun i => (rowSupport A i).card = 2)

@[simp] theorem mem_weight2Rows (A : BMat nr nc) (i : Fin nr) :
    i ∈ weight2Rows A ↔ (rowSupport A i).card = 2 := by
  simp [weight2Rows]

/-- **Double counting.**  Summing, over all columns, the number of weight-`2` rows with a `1` in that
column counts each of the `p` weight-`2` rows exactly twice. -/
theorem sum_incid (A : BMat nr nc) :
    ∑ j : Fin nc, ((weight2Rows A).filter (fun i => A i j = true)).card
      = 2 * (weight2Rows A).card := by
  classical
  have hcard : ∀ j : Fin nc, ((weight2Rows A).filter (fun i => A i j = true)).card
      = ∑ i ∈ weight2Rows A, (if A i j = true then 1 else 0) := by
    intro j
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [hcard]
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ weight2Rows A, (∑ j : Fin nc, if A i j = true then 1 else 0) = 2 := by
    intro i hi
    have h2 : (rowSupport A i).card = 2 := (mem_weight2Rows A i).mp hi
    rw [← h2, rowSupport, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- A weight-`1` row's unit column is private (incomparability), so it meets **no** weight-`2` row. -/
theorem light_col_no_weight2 (A : BMat nr nc) (hinc : RowsIncomparable A)
    {i : Fin nr} {j : Fin nc} (hi : rowSupport A i = {j}) :
    ((weight2Rows A).filter (fun i' => A i' j = true)).card = 0 := by
  classical
  rw [Finset.card_eq_zero]
  ext i'
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hi2, hij⟩
    have hpriv : A i' j = false := unit_column_private hinc hi i' (by
      rintro rfl; rw [mem_weight2Rows] at hi2; rw [hi] at hi2; simp at hi2)
    rw [hpriv] at hij; exact absurd hij (by simp)
  · intro h; exact absurd h (by simp)

/-- **Part (v)/(vi) counting core, active-column-set form.**  If all `1`s of `A` lie in columns of
`S`, and every column of `S` is incident to at most two weight-`2` rows, then `p ≤ |S| − q`.  With
`S` the `∧`-slot columns (`|S| = 2L`) this is the paper's `p ≤ 2L − q`. -/
theorem weight2Rows_card_le_active (A : BMat nr nc) (hinc : RowsIncomparable A)
    (S : Finset (Fin nc)) (hzero : ∀ j, j ∉ S → ∀ i, A i j = false)
    (hper : ∀ j ∈ S, ((weight2Rows A).filter (fun i => A i j = true)).card ≤ 2) :
    (weight2Rows A).card ≤ S.card - (lightRows A).card := by
  classical
  set q := (lightRows A).card with hq
  have hlightS : ∀ i ∈ lightRows A, ∃ j ∈ S, rowSupport A i = {j} := by
    intro i hi
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp ((mem_lightRows A i).mp hi)
    refine ⟨j, ?_, hj⟩
    by_contra hjn
    have hz := hzero j hjn i
    have hmem : j ∈ rowSupport A i := by rw [hj]; exact Finset.mem_singleton_self j
    rw [mem_rowSupport] at hmem
    rw [hz] at hmem; exact absurd hmem (by simp)
  set Lc : Finset (Fin nc) := (lightRows A).biUnion (fun i => rowSupport A i) with hLc
  have hLc_sub : Lc ⊆ S := by
    intro c hc; rw [hLc, Finset.mem_biUnion] at hc
    obtain ⟨i, hi, hci⟩ := hc
    obtain ⟨j, hjS, hji⟩ := hlightS i hi
    rw [hji] at hci; rw [Finset.mem_singleton] at hci; subst hci; exact hjS
  have hLc_card : Lc.card = q := by
    rw [hLc, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun i hi => (mem_lightRows A i).mp hi)]
      rw [Finset.sum_const, smul_eq_mul, mul_one]
    · intro i hi i' hi' hne
      rw [Function.onFun, Finset.disjoint_left]
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp ((mem_lightRows A i).mp hi)
      obtain ⟨j2, hj2⟩ := Finset.card_eq_one.mp ((mem_lightRows A i').mp hi')
      rw [hj, hj2]
      intro c hc hc'
      rw [Finset.mem_singleton] at hc hc'
      exact unit_column_injective hinc hj hj2 hne (hc.symm.trans hc')
  have hsumS : ∑ j ∈ S, ((weight2Rows A).filter (fun i => A i j = true)).card
      ≤ ∑ j ∈ S, (if j ∈ Lc then 0 else 2) := by
    apply Finset.sum_le_sum
    intro j hjS
    by_cases hj : j ∈ Lc
    · rw [if_pos hj]
      rw [hLc, Finset.mem_biUnion] at hj
      obtain ⟨i, hi, hji⟩ := hj
      obtain ⟨j2, hj2⟩ := Finset.card_eq_one.mp ((mem_lightRows A i).mp hi)
      have h1 : rowSupport A i = {j} := by
        have hjj : j = j2 := by rw [hj2] at hji; simpa using hji
        rw [hj2, hjj]
      rw [light_col_no_weight2 A hinc h1]
    · rw [if_neg hj]; exact hper j hjS
  have htotal : ∑ j : Fin nc, ((weight2Rows A).filter (fun i => A i j = true)).card
      = ∑ j ∈ S, ((weight2Rows A).filter (fun i => A i j = true)).card := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin nc)))
      (p := fun j => j ∈ S) (f := fun j => ((weight2Rows A).filter (fun i => A i j = true)).card)]
    have hout : ∑ j ∈ Finset.univ.filter (fun j : Fin nc => ¬ j ∈ S),
        ((weight2Rows A).filter (fun i => A i j = true)).card = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_filter] at hj
      have hcard0 : ((weight2Rows A).filter (fun i => A i j = true)) = ∅ := by
        ext i; rw [Finset.mem_filter]
        constructor
        · rintro ⟨_, hij⟩; rw [hzero j hj.2 i] at hij; exact absurd hij (by simp)
        · intro h; exact absurd h (by simp)
      rw [hcard0]; simp
    have hin : ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j ∈ S),
        ((weight2Rows A).filter (fun i => A i j = true)).card
        = ∑ j ∈ S, ((weight2Rows A).filter (fun i => A i j = true)).card := by
      congr 1; ext x; simp
    rw [hin, hout, add_zero]
  have hRHS : ∑ j ∈ S, (if j ∈ Lc then 0 else 2) = 2 * (S.card - q) := by
    have hcompl : ∑ j ∈ S, (if j ∈ Lc then 0 else 2)
        = ∑ j ∈ S.filter (fun j => j ∉ Lc), (2:ℕ) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro j _; by_cases h:j∈Lc <;> simp [h]
    rw [hcompl, Finset.sum_const, smul_eq_mul]
    have hc : (S.filter (fun j => j ∉ Lc)).card = S.card - q := by
      have := Finset.card_filter_add_card_filter_not (s := S) (p := fun j => j ∈ Lc)
      have h1 : (S.filter (fun j => j ∈ Lc)) = Lc := by
        apply Finset.Subset.antisymm
        · intro x hx; rw [Finset.mem_filter] at hx; exact hx.2
        · intro x hx; rw [Finset.mem_filter]; exact ⟨hLc_sub hx, hx⟩
      rw [h1, hLc_card] at this; omega
    rw [hc, Nat.mul_comm]
  have hsi := sum_incid A
  rw [← htotal] at hsumS
  rw [hsi] at hsumS
  omega

/-- **Part (v)/(vi) counting core, full-column form.**  If every column is incident to at most two
weight-`2` rows, then `p ≤ #columns − q`. -/
theorem weight2Rows_card_le (A : BMat nr nc) (hinc : RowsIncomparable A)
    (hper : ∀ j : Fin nc, ((weight2Rows A).filter (fun i => A i j = true)).card ≤ 2) :
    (weight2Rows A).card ≤ nc - (lightRows A).card := by
  classical
  have hzero : ∀ j : Fin nc, j ∉ (Finset.univ : Finset (Fin nc)) → ∀ i, A i j = false :=
    fun j hj => absurd (Finset.mem_univ j) hj
  have h := weight2Rows_card_le_active A hinc Finset.univ hzero
    (fun j _ => hper j)
  rwa [Finset.card_univ, Fintype.card_fin] at h


/-! ### The paper's matrix `Aᵀ = slotMat`: `p ≤ 2L − q` from per-slot `≤ 2` weight-2 rows -/

/-- The set of `∧`-gates. -/
noncomputable def andGateSet {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Finset (Fin gc) := by
  classical
  exact Finset.univ.filter (fun m : Fin gc => (p.lines m).op = GateOp.and)

theorem andGateSet_card {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    (andGateSet p).card = Extract.andCard p := by
  classical
  unfold andGateSet Extract.andCard; rfl

/-- The `∧`-slot columns of `slotMat`: the image of `(∧-gate, α)` under `finProdFinEquiv`. -/
noncomputable def andSlots {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Finset (Fin (gc * 2)) := by
  classical
  exact ((andGateSet p) ×ˢ (Finset.univ : Finset (Fin 2))).image
    (fun q : Fin gc × Fin 2 => finProdFinEquiv q)

theorem andSlots_card {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    (andSlots p).card = 2 * Extract.andCard p := by
  classical
  unfold andSlots
  rw [Finset.card_image_of_injective _ finProdFinEquiv.injective]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, andGateSet_card]
  ring

theorem slotMat_false_of_not_mem {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    {sl : Fin (gc * 2)} (hsl : sl ∉ andSlots p) (j : Fin n) : Extract.slotMat p j sl = false := by
  classical
  rw [← Bool.not_eq_true]
  intro htrue
  rw [Extract.slotMat_true_iff] at htrue
  obtain ⟨hand, _⟩ := htrue
  set q := (finProdFinEquiv (m:=gc) (n:=2)).symm sl with hq
  have hqmem : q ∈ (andGateSet p) ×ˢ (Finset.univ : Finset (Fin 2)) := by
    rw [Finset.mem_product]
    exact ⟨by rw [andGateSet, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hand⟩, Finset.mem_univ _⟩
  apply hsl
  unfold andSlots
  rw [Finset.mem_image]
  exact ⟨q, hqmem, by rw [hq, Equiv.apply_symm_apply]⟩

/-- **Part (v)/(vi) on the paper's matrix `Aᵀ = slotMat`.**  If every `∧`-slot column is incident to
at most two weight-2 rows, then the number `p` of weight-2 rows is at most `2L − q` (`L = #∧`,
`q` = weight-1 rows).  With part (iv)'s `q ≤ 1` this is the paper's `p ≤ 2L − q`. -/
theorem slotMat_weight2_card_le {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (h2 : 2 ≤ n) (hcomp : ∀ x, Extract.pval p o x = threshold n 2 x)
    (hper : ∀ j ∈ andSlots p,
      ((weight2Rows (Extract.slotMat p)).filter (fun i => Extract.slotMat p i j = true)).card ≤ 2) :
    (weight2Rows (Extract.slotMat p)).card
      ≤ 2 * Extract.andCard p - (lightRows (Extract.slotMat p)).card := by
  have hinc := Extract.slotMat_rows_incomparable p o h2 hcomp
  have hzero : ∀ (j : Fin (gc*2)), j ∉ andSlots p → ∀ i, Extract.slotMat p i j = false :=
    fun j hj => slotMat_false_of_not_mem p hj
  have h := weight2Rows_card_le_active (Extract.slotMat p) hinc (andSlots p) hzero hper
  rwa [andSlots_card] at h


end Counting
end Circuit
end Lin

namespace Extract

/-! ### Implicant bridge: circuit wires vs. `Lemma 2`'s `Contains`

To run the prime-implicant argument of paragraph (v) on the actual circuit, we connect each wire's
Boolean function `pval p w` to `Lemma 2`'s `Contains` predicate.  The key facts are monotonicity of
`pval p w` and that an implicant of a wire is witnessed by a variable that reaches it. -/

/-- `pval p w` is monotone in the input vector. -/
theorem pval_mono {n : ℕ} {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc) {x y : Fin n → Bool}, x ≤ y → pval p w x ≤ pval p w y := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro x y hxy
    cases w with
    | input j => simpa [pval_input] using hxy j
    | gate g =>
      by_cases hor : isOrG (p.lines g).op = true
      · rw [pval_gate_or p g ((isOrG_iff _).mp hor), pval_gate_or p g ((isOrG_iff _).mp hor)]
        have h0 := ih _ (wIdx_arg0_lt p g) hxy
        have h1 := ih _ (wIdx_arg1_lt p g) hxy
        rw [bool_le_iff] at h0 h1 ⊢
        intro h; rw [Bool.or_eq_true] at h ⊢
        rcases h with h | h
        · exact Or.inl (h0 h)
        · exact Or.inr (h1 h)
      · rw [pval_gate_and p g (isOrG_false _ hor), pval_gate_and p g (isOrG_false _ hor)]
        have h0 := ih _ (wIdx_arg0_lt p g) hxy
        have h1 := ih _ (wIdx_arg1_lt p g) hxy
        rw [bool_le_iff] at h0 h1 ⊢
        intro h; rw [Bool.and_eq_true] at h ⊢
        exact ⟨h0 h.1, h1 h.2⟩

theorem contains_input {n : ℕ} {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n)
    (I : Finset (Fin n)) : Contains (pval p (Wire.input j)) I ↔ j ∈ I := by
  simp [Contains, pval_input, bIndicator_apply]

/-- All input variables reaching a wire (descending through **both** gate kinds). -/
noncomputable def wireVars {n : ℕ} {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Wire n gc → Finset (Fin n)
  | .input j => {j}
  | .gate g => wireVars p (arg0 p g) ∪ wireVars p (arg1 p g)
termination_by w => wIdx w
decreasing_by
  · exact wIdx_arg0_lt p _
  · exact wIdx_arg1_lt p _

/-- **Lemma 2(i) at a wire (full descent).**  If `pval p w` contains `x_I`, then some variable of `I`
reaches `w`. -/
theorem wire_contains_imp {n : ℕ} {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ (w : Wire n gc) (I : Finset (Fin n)), Contains (pval p w) I → ∃ j ∈ I, j ∈ wireVars p w := by
  intro w
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    intro I hc
    cases w with
    | input j =>
      exact ⟨j, (contains_input p j I).mp hc, by rw [wireVars]; exact Finset.mem_singleton_self j⟩
    | gate g =>
      by_cases hor : isOrG (p.lines g).op = true
      · have hor' := (isOrG_iff _).mp hor
        have hc' : pval p (arg0 p g) (bIndicator I) = true ∨ pval p (arg1 p g) (bIndicator I) = true := by
          rw [Contains] at hc; rw [pval_gate_or p g hor', Bool.or_eq_true] at hc; exact hc
        rcases hc' with h | h
        · obtain ⟨j, hjI, hj⟩ := ih _ (wIdx_arg0_lt p g) I h
          exact ⟨j, hjI, by rw [wireVars]; exact Finset.mem_union_left _ hj⟩
        · obtain ⟨j, hjI, hj⟩ := ih _ (wIdx_arg1_lt p g) I h
          exact ⟨j, hjI, by rw [wireVars]; exact Finset.mem_union_right _ hj⟩
      · have hand := isOrG_false _ hor
        rw [Contains, pval_gate_and p g hand, Bool.and_eq_true] at hc
        obtain ⟨h, _⟩ := hc
        obtain ⟨j, hjI, hj⟩ := ih _ (wIdx_arg0_lt p g) I h
        exact ⟨j, hjI, by rw [wireVars]; exact Finset.mem_union_left _ hj⟩


/-! ### Auxiliary facts linking `T_n^2` semantics to `Contains`

The output of a circuit computing `T_n^2` contains the implicant `x_{a} x_{b}` for **every** pair of
distinct variables — the starting point of the prime-implicant reasoning of paragraph (v). -/

/-- A circuit computing `T_n^2` contains the implicant `x_I` for every `2`-element set `I`. -/
theorem contains_pair_of_computes {n : ℕ} {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {a b : Fin n} (hab : a ≠ b) :
    Contains (pval p o) ({a, b} : Finset (Fin n)) := by
  rw [Contains]
  rw [hcomp]
  exact threshold_two_two a b hab

/-- **Weight-1 rows of `slotMat` correspond to slot-unique variables.**  (Restatement of part (iv)'s
`lightRows_slotMat` for immediate use.)  A variable `j` has a weight-`1` row in the paper's matrix
`Aᵀ = slotMat` iff it occurs in exactly one `∧`-argument slot. -/
theorem weight_one_row_iff {n : ℕ} {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (j : Fin n) :
    Lin.MatrixFacts.rowWeight (slotMat p) j = 1 ↔ (slotOcc p j).card = 1 := by
  rw [Lin.MatrixFacts.rowWeight, rowSupport_slotMat, Finset.card_map]

/-- **Existence of a minimal true `∧`-gate at a pair.**  For any distinct `a,b`, among the `∧`-gates
that are `true` at the weight-`2` input `{a,b}` there is one of least index (`T_n^2` guarantees at
least one such gate lies above the output).  This is the gate that the prime-implicant argument of
paragraph (v) inspects. -/
theorem exists_min_and_true {n : ℕ} {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {a b : Fin n} (hab : a ≠ b) :
    ∃ k : Fin gc, (p.lines k).op = GateOp.and ∧
      pval p (Wire.gate k) (bIndicator ({a, b} : Finset (Fin n))) = true ∧
      ∀ j : Fin gc, (p.lines j).op = GateOp.and →
        pval p (Wire.gate j) (bIndicator ({a, b} : Finset (Fin n))) = true → k.val ≤ j.val := by
  classical
  have hov : ovars p o = ∅ := ovars_output_empty p o (by omega) hcomp
  have hout : pval p o (bIndicator ({a, b} : Finset (Fin n))) = true := by
    rw [hcomp, threshold_two_two a b hab]
  obtain ⟨m, hmL, hum⟩ := (pval_output_iff p o hov _).mp hout
  have handm : (p.lines m).op = GateOp.and := oleaves_inr_is_and p o m hmL
  set S : Finset (Fin gc) := Finset.univ.filter (fun j => (p.lines j).op = GateOp.and ∧
    pval p (Wire.gate j) (bIndicator ({a, b} : Finset (Fin n))) = true) with hS
  have hne : S.Nonempty := ⟨m, by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, handm, hum⟩⟩
  obtain ⟨k, hkS, hkmin⟩ := Finset.exists_min_image S (fun j => j.val) hne
  rw [hS, Finset.mem_filter] at hkS
  obtain ⟨_, handk, htruek⟩ := hkS
  refine ⟨k, handk, htruek, ?_⟩
  intro j handj htruej
  apply hkmin j
  rw [hS, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, handj, htruej⟩

/-- **Two weight-`2` variables sharing a slot are opposite in some `∧`-gate.**  If `a, b` each occur
in exactly two `∧`-argument slots and share a slot `s0`, then the minimal `∧`-gate true at `{a,b}`
has `a, b` in *opposite* argument slots.  This is the structural engine of paragraph (v)'s `r ≤ 2`. -/
theorem opposite_of_share_slot {n : ℕ} {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {a b : Fin n} (hab : a ≠ b)
    (ha : (slotOcc p a).card = 2) (hb : (slotOcc p b).card = 2)
    (s0 : Fin gc × Fin 2) (hsa : slotHas p a s0) (hsb : slotHas p b s0) :
    ∃ i : Fin gc, (p.lines i).op = GateOp.and ∧
      ((a ∈ ovars p (argW p i 0) ∧ b ∈ ovars p (argW p i 1)) ∨
       (a ∈ ovars p (argW p i 1) ∧ b ∈ ovars p (argW p i 0))) := by
  classical
  obtain ⟨k, handk, htruek, hkmin⟩ := exists_min_and_true p o hcomp hab
  have h0 := min_gate_arg_var p handk hkmin htruek 0
  have h1 := min_gate_arg_var p handk hkmin htruek 1
  rcases h0 with ha0 | hb0 <;> rcases h1 with ha1 | hb1
  · refine ⟨k, handk, ?_⟩
    have hk0mem : (⟨k, 0⟩ : Fin gc × Fin 2) ∈ slotOcc p a := (mem_slotOcc p a _).mpr ⟨handk, ha0⟩
    have hk1mem : (⟨k, 1⟩ : Fin gc × Fin 2) ∈ slotOcc p a := (mem_slotOcc p a _).mpr ⟨handk, ha1⟩
    have hne01 : (⟨k, 0⟩ : Fin gc × Fin 2) ≠ ⟨k, 1⟩ := by simp
    have hsub : ({⟨k,0⟩, ⟨k,1⟩} : Finset (Fin gc × Fin 2)) ⊆ slotOcc p a := by
      intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exacts [hk0mem, hk1mem]
    have heq : slotOcc p a = {⟨k,0⟩, ⟨k,1⟩} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne01, ha])).symm ▸ rfl
    have hs0mem : s0 ∈ slotOcc p a := (mem_slotOcc p a s0).mpr hsa
    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hs0mem
    have hbs0 : b ∈ ovars p (argW p s0.1 s0.2) := hsb.2
    rcases hs0mem with e | e
    · have hk : s0.1 = k := congrArg Prod.fst e
      have hsnd : s0.2 = 0 := congrArg Prod.snd e
      have hbf : b ∈ ovars p (argW p k 0) := by rw [← hk, ← hsnd]; exact hbs0
      exact Or.inr ⟨ha1, hbf⟩
    · have hk : s0.1 = k := congrArg Prod.fst e
      have hsnd : s0.2 = 1 := congrArg Prod.snd e
      have hbf : b ∈ ovars p (argW p k 1) := by rw [← hk, ← hsnd]; exact hbs0
      exact Or.inl ⟨ha0, hbf⟩
  · exact ⟨k, handk, Or.inl ⟨ha0, hb1⟩⟩
  · exact ⟨k, handk, Or.inr ⟨ha1, hb0⟩⟩
  · refine ⟨k, handk, ?_⟩
    have hk0mem : (⟨k, 0⟩ : Fin gc × Fin 2) ∈ slotOcc p b := (mem_slotOcc p b _).mpr ⟨handk, hb0⟩
    have hk1mem : (⟨k, 1⟩ : Fin gc × Fin 2) ∈ slotOcc p b := (mem_slotOcc p b _).mpr ⟨handk, hb1⟩
    have hne01 : (⟨k, 0⟩ : Fin gc × Fin 2) ≠ ⟨k, 1⟩ := by simp
    have hsub : ({⟨k,0⟩, ⟨k,1⟩} : Finset (Fin gc × Fin 2)) ⊆ slotOcc p b := by
      intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exacts [hk0mem, hk1mem]
    have heq : slotOcc p b = {⟨k,0⟩, ⟨k,1⟩} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne01, hb])).symm ▸ rfl
    have hs0mem : s0 ∈ slotOcc p b := (mem_slotOcc p b s0).mpr hsb
    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hs0mem
    have has0 : a ∈ ovars p (argW p s0.1 s0.2) := hsa.2
    rcases hs0mem with e | e
    · have hk : s0.1 = k := congrArg Prod.fst e
      have hsnd : s0.2 = 0 := congrArg Prod.snd e
      have haf : a ∈ ovars p (argW p k 0) := by rw [← hk, ← hsnd]; exact has0
      exact Or.inl ⟨haf, hb1⟩
    · have hk : s0.1 = k := congrArg Prod.fst e
      have hsnd : s0.2 = 1 := congrArg Prod.snd e
      have haf : a ∈ ovars p (argW p k 1) := by rw [← hk, ← hsnd]; exact has0
      exact Or.inr ⟨haf, hb0⟩
/-! ### Structural engines toward part (v): twin-impossibility and the 3-sharing reduction

The paragraph-(v) crux (every AND-slot column carries at most two weight-2 rows) rests on the
impossibility of three weight-2 variables sharing one argument slot.  We prove here, in the genuine
paper model (arbitrary argument wires g_{i,alpha}), three axiom-clean structural facts:

* `twins_impossible`: two distinct variables cannot occupy exactly the same set of AND-slots;
* `pair_classification`: two weight-2 variables sharing a slot are opposite in a common AND-gate
  only if their private slots are the two arguments of one gate, or one private slot is the sibling
  of the shared slot;
* `three_share_forces_both`: if three weight-2 variables share a slot, one of them must additionally
  occupy the sibling slot (both arguments of the shared gate).

These reduce the residual T_n^2-semantic step of paragraph (v) to the paper's prime-implicant
argument (Lemma 2(iii)) applied at a both-arguments variable. -/

theorem twins_impossible {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {b c : Fin n} (hbc : b ≠ c) (htwin : slotOcc p b = slotOcc p c) : False := by
  classical
  have hov : ovars p o = ∅ := ovars_output_empty p o hn hcomp
  have houtTrue : pval p o (bIndicator ({b, c} : Finset (Fin n))) = true := by
    rw [hcomp, threshold_two_two b c hbc]
  have houtFalse : pval p o (bIndicator ({b} : Finset (Fin n))) = false := by
    rw [hcomp]; exact threshold_two_one hn b
  have key : ∀ (W : Wire n gc), c ∉ ovars p W →
      pval p W (bIndicator ({b, c} : Finset (Fin n))) = true →
      pval p W (bIndicator ({b} : Finset (Fin n))) = false → False := by
    intro W
    induction W using (measure wIdx).wf.induction with
    | _ W ih =>
      intro hWnote hWtrue hWfalse
      have hcb : c ≠ b := hbc.symm
      have htrue' : pval p W (bIndicator ({c, b} : Finset (Fin n))) = true := by
        rw [Finset.pair_comm]; exact hWtrue
      obtain ⟨i, hilt, hiand, higT, higF, hcin⟩ :=
        change_witness p hcb W htrue' hWfalse hWnote
      have higT' : pval p (Wire.gate i) (bIndicator ({b, c} : Finset (Fin n))) = true := by
        rw [Finset.pair_comm]; exact higT
      have slotc_of : ∀ (t : Fin 2), c ∈ ovars p (argW p i t) → b ∈ ovars p (argW p i t) := by
        intro t ht
        have scmem : (⟨i, t⟩ : Fin gc × Fin 2) ∈ slotOcc p c :=
          (mem_slotOcc p c _).mpr ⟨hiand, ht⟩
        have sbmem : (⟨i, t⟩ : Fin gc × Fin 2) ∈ slotOcc p b := by rw [htwin]; exact scmem
        exact ((mem_slotOcc p b _).mp sbmem).2
      have hargsT : ∀ t : Fin 2,
          pval p (argW p i t) (bIndicator ({b, c} : Finset (Fin n))) = true := by
        intro t
        have h := higT'
        rw [pval_gate_and p i hiand, Bool.and_eq_true] at h
        fin_cases t
        · simpa using h.1
        · simpa using h.2
      have hgateF : pval p (arg0 p i) (bIndicator ({b} : Finset (Fin n))) = false ∨
          pval p (arg1 p i) (bIndicator ({b} : Finset (Fin n))) = false := by
        have h := higF
        rw [pval_gate_and p i hiand, Bool.and_eq_false_iff] at h; exact h
      have step0 : c ∈ ovars p (argW p i 0) → False := by
        intro ht
        have hbarg : b ∈ ovars p (argW p i 0) := slotc_of 0 ht
        have hbt : pval p (arg0 p i) (bIndicator ({b} : Finset (Fin n))) = true := by
          have := pval_true_of_mem p (argW p i 0) b (bIndicator ({b} : Finset (Fin n))) hbarg (by simp)
          simpa only [argW_zero] using this
        have harg1F : pval p (arg1 p i) (bIndicator ({b} : Finset (Fin n))) = false := by
          rcases hgateF with h | h
          · rw [hbt] at h; exact absurd h (by simp)
          · exact h
        have harg1T : pval p (arg1 p i) (bIndicator ({b, c} : Finset (Fin n))) = true := hargsT 1
        by_cases hc1 : c ∈ ovars p (arg1 p i)
        · have hb1 : b ∈ ovars p (arg1 p i) := by
            have := slotc_of 1 (by simpa only [argW_one] using hc1); simpa only [argW_one] using this
          have : pval p (arg1 p i) (bIndicator ({b} : Finset (Fin n))) = true :=
            pval_true_of_mem p (arg1 p i) b _ hb1 (by simp [bIndicator_apply])
          rw [harg1F] at this; exact absurd this (by simp)
        · have hlt : wIdx (arg1 p i) < wIdx W := by
            have := wIdx_arg1_le p i; omega
          exact ih (arg1 p i) hlt hc1 harg1T harg1F
      have step1 : c ∈ ovars p (argW p i 1) → False := by
        intro ht
        have hbarg : b ∈ ovars p (argW p i 1) := slotc_of 1 ht
        have hbt : pval p (arg1 p i) (bIndicator ({b} : Finset (Fin n))) = true := by
          have := pval_true_of_mem p (argW p i 1) b (bIndicator ({b} : Finset (Fin n))) hbarg (by simp)
          simpa only [argW_one] using this
        have harg0F : pval p (arg0 p i) (bIndicator ({b} : Finset (Fin n))) = false := by
          rcases hgateF with h | h
          · exact h
          · rw [hbt] at h; exact absurd h (by simp)
        have harg0T : pval p (arg0 p i) (bIndicator ({b, c} : Finset (Fin n))) = true := hargsT 0
        by_cases hc0 : c ∈ ovars p (arg0 p i)
        · have hb0 : b ∈ ovars p (arg0 p i) := by
            have := slotc_of 0 (by simpa only [argW_zero] using hc0); simpa only [argW_zero] using this
          have : pval p (arg0 p i) (bIndicator ({b} : Finset (Fin n))) = true :=
            pval_true_of_mem p (arg0 p i) b _ hb0 (by simp [bIndicator_apply])
          rw [harg0F] at this; exact absurd this (by simp)
        · have hlt : wIdx (arg0 p i) < wIdx W := by
            have := wIdx_arg0_le p i; omega
          exact ih (arg0 p i) hlt hc0 harg0T harg0F
      rcases hcin with h0 | h1
      · exact step0 h0
      · exact step1 h1
  exact key o (by rw [hov]; exact Finset.notMem_empty _) houtTrue houtFalse

theorem slot_of_mem {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) {a : Fin n}
    {s0 pa : Fin gc × Fin 2} (hs : slotOcc p a = {s0, pa})
    {i : Fin gc} {t : Fin 2} (hand : (p.lines i).op = GateOp.and)
    (hmem : a ∈ ovars p (argW p i t)) :
    (⟨i, t⟩ : Fin gc × Fin 2) = s0 ∨ (⟨i, t⟩ : Fin gc × Fin 2) = pa := by
  have hmem' : (⟨i, t⟩ : Fin gc × Fin 2) ∈ slotOcc p a := (mem_slotOcc p a _).mpr ⟨hand, hmem⟩
  rw [hs, Finset.mem_insert, Finset.mem_singleton] at hmem'
  exact hmem'

theorem one_sub_self_fin2 (t : Fin 2) : t ≠ 1 - t := by fin_cases t <;> decide

theorem fin2_three_distinct (pa pb pc : Fin 2) (h1 : pa ≠ pb) (h2 : pa ≠ pc) (h3 : pb ≠ pc) : False := by
  fin_cases pa <;> fin_cases pb <;> fin_cases pc <;> simp_all

theorem pair_classification {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    {a b : Fin n} {s0 pa pb : Fin gc × Fin 2}
    (hsa : slotOcc p a = {s0, pa}) (hsb : slotOcc p b = {s0, pb})
    {i : Fin gc} (hiand : (p.lines i).op = GateOp.and)
    (hopp : (a ∈ ovars p (argW p i 0) ∧ b ∈ ovars p (argW p i 1)) ∨
            (a ∈ ovars p (argW p i 1) ∧ b ∈ ovars p (argW p i 0))) :
    pa = (s0.1, 1 - s0.2) ∨ pb = (s0.1, 1 - s0.2) ∨ (pa.1 = pb.1 ∧ pa.2 ≠ pb.2) := by
  obtain ⟨t, hxt, hyt⟩ :
      ∃ t : Fin 2, a ∈ ovars p (argW p i t) ∧ b ∈ ovars p (argW p i (1 - t)) := by
    rcases hopp with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨0, h, by simpa using h'⟩
    · exact ⟨1, h, by simpa using h'⟩
  have ha1 := slot_of_mem p hsa hiand hxt
  have hb1 := slot_of_mem p hsb hiand hyt
  rcases ha1 with ha_s0 | ha_pa <;> rcases hb1 with hb_s0 | hb_pb
  · exfalso
    have ht : t = s0.2 := congrArg Prod.snd ha_s0
    have ht' : 1 - t = s0.2 := congrArg Prod.snd hb_s0
    have : t = 1 - t := ht.trans ht'.symm
    exact one_sub_self_fin2 t this
  · right; left
    have ht : t = s0.2 := congrArg Prod.snd ha_s0
    have hi : i = s0.1 := congrArg Prod.fst ha_s0
    rw [← hb_pb, hi, ht]
  · left
    have ht : 1 - t = s0.2 := congrArg Prod.snd hb_s0
    have hi : i = s0.1 := congrArg Prod.fst hb_s0
    have ht2 : t = 1 - s0.2 := by
      have e : t = 1 - (1 - t) := by fin_cases t <;> rfl
      rw [e, ht]
    rw [← ha_pa, hi, ht2]
  · right; right
    refine ⟨?_, ?_⟩
    · rw [(congrArg Prod.fst ha_pa).symm, (congrArg Prod.fst hb_pb).symm]
    · intro hcontra
      have e1 : (i, t).2 = pa.2 := congrArg Prod.snd ha_pa
      have e2 : (i, 1 - t).2 = pb.2 := congrArg Prod.snd hb_pb
      simp only at e1 e2
      have hh : t = 1 - t := e1.trans (hcontra.trans e2.symm)
      exact one_sub_self_fin2 t hh

theorem share_two_slots {gc : ℕ} (P : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval P o x = threshold n 2 x)
    {a b : Fin n} (hab : a ≠ b) (s0 q1 : Fin gc × Fin 2) (hps : q1 ≠ s0)
    (ha : (slotOcc P a).card = 2) (hb : (slotOcc P b).card = 2)
    (ha0 : slotHas P a s0) (hap : slotHas P a q1)
    (hb0 : slotHas P b s0) (hbp : slotHas P b q1) : False := by
  have hsa : slotOcc P a = {s0, q1} := by
    have hsub : ({s0, q1} : Finset (Fin gc × Fin 2)) ⊆ slotOcc P a := by
      intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (mem_slotOcc P a _).mpr ha0
      · exact (mem_slotOcc P a _).mpr hap
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hps.symm, ha])).symm ▸ rfl
  have hsb : slotOcc P b = {s0, q1} := by
    have hsub : ({s0, q1} : Finset (Fin gc × Fin 2)) ⊆ slotOcc P b := by
      intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (mem_slotOcc P b _).mpr hb0
      · exact (mem_slotOcc P b _).mpr hbp
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hps.symm, hb])).symm ▸ rfl
  exact twins_impossible P o hn hcomp hab (by rw [hsa, hsb])

/-- **Three-sharing reduction.** In a `T_n^2`-circuit, if three distinct weight-2 variables occupy a
common slot `s0`, then one of them also occupies the **sibling** slot `(s0.1, 1-s0.2)` — equivalently,
its private slot is `sib`, so it occupies *both* argument slots of the gate `s0.1`. -/
theorem three_share_forces_both {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (slotOcc p a).card = 2) (hb : (slotOcc p b).card = 2) (hc : (slotOcc p c).card = 2)
    (s0 : Fin gc × Fin 2) (hsa : slotHas p a s0) (hsb : slotHas p b s0) (hsc : slotHas p c s0) :
    ∃ x ∈ ({a, b, c} : Finset (Fin n)), ∃ px, px ≠ s0 ∧ slotOcc p x = {s0, px} ∧
      px = (s0.1, 1 - s0.2) := by
  classical
  have priv : ∀ (x : Fin n), (slotOcc p x).card = 2 → slotHas p x s0 →
      ∃ px : Fin gc × Fin 2, px ≠ s0 ∧ slotOcc p x = {s0, px} := by
    intro x hx hxs
    obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hx
    have hxmem : s0 ∈ slotOcc p x := (mem_slotOcc p x s0).mpr hxs
    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hxmem
    rcases hxmem with e | e
    · refine ⟨v, ?_, ?_⟩
      · intro h; exact huv (e.symm.trans h.symm)
      · rw [heq, e, Finset.pair_comm]
    · refine ⟨u, ?_, ?_⟩
      · intro h; exact huv (h.trans e)
      · rw [heq, e, Finset.pair_comm]
  obtain ⟨pa, hpa_ne, hsa'⟩ := priv a ha hsa
  obtain ⟨pb, hpb_ne, hsb'⟩ := priv b hb hsb
  obtain ⟨pc, hpc_ne, hsc'⟩ := priv c hc hsc
  -- pairwise distinct via twins impossibility
  have hdab : pa ≠ pb := by
    intro h
    exact twins_impossible p o hn hcomp hab (by rw [hsa', hsb', h])
  have hdac : pa ≠ pc := by
    intro h
    exact twins_impossible p o hn hcomp hac (by rw [hsa', hsc', h])
  have hdbc : pb ≠ pc := by
    intro h
    exact twins_impossible p o hn hcomp hbc (by rw [hsb', hsc', h])
  -- opposition and classification for each pair
  have class_of : ∀ {x y : Fin n} {qx qy : Fin gc × Fin 2}, x ≠ y →
      (slotOcc p x).card = 2 → (slotOcc p y).card = 2 →
      slotOcc p x = {s0, qx} → slotOcc p y = {s0, qy} →
      slotHas p x s0 → slotHas p y s0 →
      qx = (s0.1, 1 - s0.2) ∨ qy = (s0.1, 1 - s0.2) ∨ (qx.1 = qy.1 ∧ qx.2 ≠ qy.2) := by
    intro x y qx qy hxy hx2 hy2 hqxeq hqyeq hxs hys
    obtain ⟨i, hiand, hopp⟩ := opposite_of_share_slot p o hcomp hxy hx2 hy2 s0 hxs hys
    exact pair_classification p hqxeq hqyeq hiand hopp
  have cab := class_of hab ha hb hsa' hsb' hsa hsb
  have cac := class_of hac ha hc hsa' hsc' hsa hsc
  have cbc := class_of hbc hb hc hsb' hsc' hsb hsc
  -- pigeonhole: at least one private slot equals sib
  by_contra hnone
  push_neg at hnone
  -- hnone : ∀ x, ... none equal sib in the sense; extract
  have npa : pa ≠ (s0.1, 1 - s0.2) := by
    intro h; exact hnone a (Finset.mem_insert_self a _) pa hpa_ne hsa' h
  have npb : pb ≠ (s0.1, 1 - s0.2) := by
    intro h
    exact hnone b (by simp) pb hpb_ne hsb' h
  have npc : pc ≠ (s0.1, 1 - s0.2) := by
    intro h; exact hnone c (by simp) pc hpc_ne hsc' h
  have eab := cab.resolve_left npa |>.resolve_left npb
  have eac := cac.resolve_left npa |>.resolve_left npc
  have ebc := cbc.resolve_left npb |>.resolve_left npc
  exact fin2_three_distinct pa.2 pb.2 pc.2
    (fun h => hdab (Prod.ext eab.1 h)) (fun h => hdac (Prod.ext eac.1 h)) (fun h => hdbc (Prod.ext ebc.1 h))

/-! ### Bridge: the per-column hypothesis `hper` of paragraph (v) ⟺ "no slot carries 3 weight-2 vars"

`hper` says each column of the slot matrix has at most two weight-2 rows.  Via
`rowSupport_slotMat` (the row support of `slotMat` is `slotOcc` mapped through `finProdFinEquiv`), a
column carries `≥ 3` weight-2 rows **iff** three distinct weight-2 variables occupy that slot.
Hence `hper` is equivalent to the structural statement "no `∧`-argument slot is shared by three
weight-2 variables", which `three_share_forces_both` reduces to the both-arguments configuration. -/

theorem weight2Rows_slotMat {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n) :
    j ∈ ThreshMon.Lin.Circuit.Counting.weight2Rows (slotMat p) ↔ (slotOcc p j).card = 2 := by
  rw [ThreshMon.Lin.Circuit.Counting.mem_weight2Rows, rowSupport_slotMat, Finset.card_map]

theorem slotMat_col_true {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n)
    (sl : Fin (gc*2)) :
    slotMat p j sl = true ↔ slotHas p j ((finProdFinEquiv (m := gc) (n := 2)).symm sl) :=
  slotMat_true_iff p j sl

/-- Three weight-2 variables sharing a slot make the corresponding column of `slotMat` carry at
least three weight-2 rows. -/
theorem three_share_imp_col {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (sl : Fin (gc*2))
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (slotOcc p a).card = 2) (hb : (slotOcc p b).card = 2) (hc : (slotOcc p c).card = 2)
    (hsa : slotHas p a ((finProdFinEquiv (m := gc) (n := 2)).symm sl))
    (hsb : slotHas p b ((finProdFinEquiv (m := gc) (n := 2)).symm sl))
    (hsc : slotHas p c ((finProdFinEquiv (m := gc) (n := 2)).symm sl)) :
    3 ≤ ((ThreshMon.Lin.Circuit.Counting.weight2Rows (slotMat p)).filter
      (fun j => slotMat p j sl = true)).card := by
  classical
  have hma : a ∈ (ThreshMon.Lin.Circuit.Counting.weight2Rows (slotMat p)).filter
      (fun j => slotMat p j sl = true) :=
    Finset.mem_filter.mpr ⟨weight2Rows_slotMat p a |>.mpr ha, slotMat_col_true p a sl |>.mpr hsa⟩
  have hmb : b ∈ (ThreshMon.Lin.Circuit.Counting.weight2Rows (slotMat p)).filter
      (fun j => slotMat p j sl = true) :=
    Finset.mem_filter.mpr ⟨weight2Rows_slotMat p b |>.mpr hb, slotMat_col_true p b sl |>.mpr hsb⟩
  have hmc : c ∈ (ThreshMon.Lin.Circuit.Counting.weight2Rows (slotMat p)).filter
      (fun j => slotMat p j sl = true) :=
    Finset.mem_filter.mpr ⟨weight2Rows_slotMat p c |>.mpr hc, slotMat_col_true p c sl |>.mpr hsc⟩
  have h3 : ({a, b, c} : Finset (Fin n)) ⊆
      (ThreshMon.Lin.Circuit.Counting.weight2Rows (slotMat p)).filter (fun j => slotMat p j sl = true) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [hma, hmb, hmc]
  have hcard3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  calc 3 = ({a, b, c} : Finset (Fin n)).card := hcard3.symm
    _ ≤ _ := Finset.card_le_card h3


/-- **Three-sharing forces the shared gate to be dead.**  Combining `three_share_forces_both` (some
sharing variable occupies *both* arguments of the shared gate `s0.1`) with
`both_args_gate_not_orleaf`, the shared gate cannot be an OR-leaf of the output: it is never "live".
Hence, in a `T_n^2` circuit, three weight-2 variables sharing a slot `s0` force `s0.1` to be a
*nested* `∧`-gate (an argument leaf of some other gate), never a top-level output leaf. -/
theorem both_args_at {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) (g : Fin gc) (a : Fin n)
    (hand : (p.lines g).op = GateOp.and)
    (hhas : ∀ t : Fin 2, a ∈ ovars p (argW p g t)) : Sum.inr g ∉ oleaves p o :=
  both_args_gate_not_orleaf (a := a) p o hn hcomp g hand (hhas 0) (hhas 1)

theorem mem_both_of_mem_compl {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    {a : Fin n} {g : Fin gc} {α : Fin 2}
    (h1 : a ∈ ovars p (argW p g α)) (h2 : a ∈ ovars p (argW p g (1 - α))) :
    ∀ t : Fin 2, a ∈ ovars p (argW p g t) := by
  intro t
  fin_cases α <;> fin_cases t <;> simp_all

theorem three_share_dead_gate {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (slotOcc p a).card = 2) (hb : (slotOcc p b).card = 2) (hc : (slotOcc p c).card = 2)
    (s0 : Fin gc × Fin 2) (hsa : slotHas p a s0) (hsb : slotHas p b s0) (hsc : slotHas p c s0) :
    Sum.inr s0.1 ∉ oleaves p o := by
  obtain ⟨x, -, px, hpxne, hxocc, hpxsib⟩ :=
    three_share_forces_both p o hn hcomp hab hac hbc ha hb hc s0 hsa hsb hsc
  have hs0mem : s0 ∈ slotOcc p x := by rw [hxocc]; exact Finset.mem_insert_self _ _
  have hs0has : slotHas p x s0 := (mem_slotOcc p x s0).mp hs0mem
  have hpxmem : px ∈ slotOcc p x := by
    rw [hxocc]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self px)
  have hpxhas : slotHas p x (s0.1, 1 - s0.2) := by
    rw [← hpxsib]; exact (mem_slotOcc p x px).mp hpxmem
  obtain ⟨hand, hs0arg⟩ := hs0has
  exact both_args_at p o hn hcomp s0.1 x hand
    (mem_both_of_mem_compl p hs0arg hpxhas.2)


/-! ### Relevance of every variable (`T_n^2` is sensitive to each coordinate)

A clean structural consequence of `T_n^2` semantics: no variable is *inert*.  This is the sanity
fact behind the `no_zero_column` hypothesis of the extracted matrix (every variable really occurs in
some `∧`-argument slot). -/

/-- **Relevance.**  In a `T_n^2` circuit (`3 ≤ n`), for every variable `x` there is a partner `y`
with the output `false` at `{y}` and `true` at `{x,y}`. -/
theorem variable_relevant {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 3 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) (x : Fin n) :
    ∃ y : Fin n, y ≠ x ∧
      pval p o (bIndicator ({y} : Finset (Fin n))) = false ∧
      pval p o (bIndicator ({x, y} : Finset (Fin n))) = true := by
  obtain ⟨y, hyx⟩ : ∃ y : Fin n, y ≠ x := by
    have hlt : ({x} : Finset (Fin n)).card < Fintype.card (Fin n) := by
      rw [Finset.card_singleton, Fintype.card_fin]; omega
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨y, by simpa using hy⟩
  refine ⟨y, hyx, ?_, ?_⟩
  · rw [hcomp]; exact threshold_two_one (by omega) y
  · rw [hcomp]; exact threshold_two_two x y hyx.symm

/-- **No variable is inert.**  In a `T_n^2` circuit (`3 ≤ n`), flipping any single variable can
change the output — so every variable occurs in the circuit's computation. -/
theorem not_inert {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 3 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) (x : Fin n) :
    ¬ (∀ (z : Fin n → Bool), pval p o z = pval p o (Function.update z x (!z x))) := by
  intro hinert
  obtain ⟨y, hyx, h1, h2⟩ := variable_relevant p o hn hcomp x
  have hy_false : bIndicator ({y} : Finset (Fin n)) x = false := by
    simp [bIndicator_apply, hyx.symm]
  have hupd : Function.update (bIndicator ({y} : Finset (Fin n))) x (!bIndicator ({y} : Finset (Fin n)) x)
      = bIndicator ({x, y} : Finset (Fin n)) := by
    rw [hy_false]
    funext z
    by_cases hz : z = x
    · subst hz; simp [Function.update, bIndicator_apply]
    · simp [Function.update, bIndicator_apply, hz]
  have := hinert (bIndicator ({y} : Finset (Fin n)))
  rw [hupd, h1] at this
  rw [h2] at this
  exact Bool.false_ne_true this


/-! ### Gluing: "no slot carries three weight-2 variables" ⇒ the per-column hypothesis `hper`

`col_ge_three_imp_three_share`: a column of `slotMat` with `≥ 3` weight-2 rows yields three distinct
weight-2 variables occupying the corresponding slot.  Contrapositive: if no `∧`-slot is shared by
three weight-2 variables, then every column of `slotMat` has at most two weight-2 rows — exactly
`hper` of paragraph (v).  Combining with `three_share_forces_both`/`three_share_dead_gate`, the entire
per-column bound is reduced to the single `T_n^2`-semantic statement "three weight-2 variables cannot
share a slot". -/

theorem exists_three_distinct {α} [DecidableEq α] (F : Finset α) (h : 3 ≤ F.card) :
    ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have h2 : 2 ≤ (F.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (F.erase a).card)
  have hbF : b ∈ F := Finset.mem_of_mem_erase hb
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have h1 : 1 ≤ ((F.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((F.erase a).erase b).card)
  have hcF : c ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
  exact ⟨a, ha, b, hbF, c, hcF, hba.symm, hca.symm, hcb.symm⟩

theorem col_ge_three_imp_three_share {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (sl : Fin (gc*2))
    (h3 : 3 ≤ ((ThreshMon.Lin.Circuit.Counting.weight2Rows (slotMat p)).filter
      (fun j => slotMat p j sl = true)).card) :
    ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (slotOcc p a).card = 2 ∧ (slotOcc p b).card = 2 ∧ (slotOcc p c).card = 2 ∧
      slotHas p a ((finProdFinEquiv (m := gc) (n := 2)).symm sl) ∧
      slotHas p b ((finProdFinEquiv (m := gc) (n := 2)).symm sl) ∧
      slotHas p c ((finProdFinEquiv (m := gc) (n := 2)).symm sl) := by
  classical
  set F := (ThreshMon.Lin.Circuit.Counting.weight2Rows (slotMat p)).filter
      (fun j => slotMat p j sl = true) with hF
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := exists_three_distinct F h3
  have hmem : ∀ x ∈ F, (slotOcc p x).card = 2 ∧ slotHas p x ((finProdFinEquiv (m := gc) (n := 2)).symm sl) := by
    intro x hx
    rw [hF, Finset.mem_filter] at hx
    obtain ⟨hx1, hx2⟩ := hx
    exact ⟨(weight2Rows_slotMat p x).mp hx1, (slotMat_col_true p x sl).mp hx2⟩
  obtain ⟨ha2, has⟩ := hmem a ha
  obtain ⟨hb2, hbs⟩ := hmem b hb
  obtain ⟨hc2, hcs⟩ := hmem c hc
  exact ⟨a, b, c, hab, hac, hbc, ha2, hb2, hc2, has, hbs, hcs⟩

theorem hper_of_no_three_share {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (hno3 : ∀ (sl : Fin (gc*2)) (a b c : Fin n), a ≠ b → a ≠ c → b ≠ c →
      (slotOcc p a).card = 2 → (slotOcc p b).card = 2 → (slotOcc p c).card = 2 →
      ¬ (slotHas p a ((finProdFinEquiv (m := gc) (n := 2)).symm sl) ∧
         slotHas p b ((finProdFinEquiv (m := gc) (n := 2)).symm sl) ∧
         slotHas p c ((finProdFinEquiv (m := gc) (n := 2)).symm sl))) :
    ∀ j ∈ ThreshMon.Lin.Circuit.Counting.andSlots p,
      ((ThreshMon.Lin.Circuit.Counting.weight2Rows (slotMat p)).filter (fun i => slotMat p i j = true)).card ≤ 2 := by
  intro j _
  by_contra h
  push_neg at h
  obtain ⟨a, b, c, hab, hac, hbc, ha2, hb2, hc2, has, hbs, hcs⟩ :=
    col_ge_three_imp_three_share p j (by omega)
  exact hno3 j a b c hab hac hbc ha2 hb2 hc2 ⟨has, hbs, hcs⟩


/-- **Capstone: `p ≤ 2L − q` on the paper's matrix `Aᵀ`, from "no slot carries three weight-2
variables".**  This is exactly paragraph (v)'s `p ≤ 2L − q`, the counting input of step (vi),
reduced to the single `T_n^2`-semantic structural statement (`hno3`). -/
theorem slotMat_p_le {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (h2 : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    (hno3 : ∀ (sl : Fin (gc*2)) (a b c : Fin n), a ≠ b → a ≠ c → b ≠ c →
      (slotOcc p a).card = 2 → (slotOcc p b).card = 2 → (slotOcc p c).card = 2 →
      ¬ (slotHas p a ((finProdFinEquiv (m := gc) (n := 2)).symm sl) ∧
         slotHas p b ((finProdFinEquiv (m := gc) (n := 2)).symm sl) ∧
         slotHas p c ((finProdFinEquiv (m := gc) (n := 2)).symm sl))) :
    (ThreshMon.Lin.Circuit.Counting.weight2Rows (slotMat p)).card
      ≤ 2 * andCard p - (ThreshMon.Lin.Circuit.lightRows (slotMat p)).card := by
  apply ThreshMon.Lin.Circuit.Counting.slotMat_weight2_card_le p o h2 hcomp
  exact hper_of_no_three_share p hno3


/-- **Classification of the opposition gate.**  For two weight-2 variables `a,b` with slots
`{s0,pa}`, `{s0,pb}` sharing `s0`, the `∧`-gate `i` in which they appear in opposite argument slots
satisfies `i = s0.1` (opposition inside the shared gate, so a private slot is the *sibling* of `s0`)
or `i = pa.1 = pb.1` (their private slots are opposite arguments of one common gate). -/
theorem opposite_gate_classification {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {a b : Fin n} (hab : a ≠ b)
    (ha : (slotOcc p a).card = 2) (hb : (slotOcc p b).card = 2)
    (s0 pa pb : Fin gc × Fin 2) (hpa : pa ≠ s0) (hpb : pb ≠ s0)
    (hsa : slotOcc p a = {s0, pa}) (hsb : slotOcc p b = {s0, pb})
    (i : Fin gc) (hiand : (p.lines i).op = GateOp.and)
    (hopp : (a ∈ ovars p (argW p i 0) ∧ b ∈ ovars p (argW p i 1)) ∨
            (a ∈ ovars p (argW p i 1) ∧ b ∈ ovars p (argW p i 0))) :
    i = s0.1 ∨ (i = pa.1 ∧ i = pb.1) := by
  obtain ⟨t, hxt, hyt⟩ :
      ∃ t : Fin 2, a ∈ ovars p (argW p i t) ∧ b ∈ ovars p (argW p i (1 - t)) := by
    rcases hopp with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨0, h, by simpa using h'⟩
    · exact ⟨1, h, by simpa using h'⟩
  have ha_slot : (⟨i, t⟩ : Fin gc × Fin 2) ∈ slotOcc p a := (mem_slotOcc p a _).mpr ⟨hiand, hxt⟩
  have hb_slot : (⟨i, 1 - t⟩ : Fin gc × Fin 2) ∈ slotOcc p b := (mem_slotOcc p b _).mpr ⟨hiand, hyt⟩
  rw [hsa] at ha_slot
  rw [hsb] at hb_slot
  rw [Finset.mem_insert, Finset.mem_singleton] at ha_slot hb_slot
  rcases ha_slot with ha0 | hap <;> rcases hb_slot with hb0 | hbp
  · exfalso
    have e1 : (⟨i, t⟩ : Fin gc × Fin 2) = s0 := ha0
    have e2 : (⟨i, 1 - t⟩ : Fin gc × Fin 2) = s0 := hb0
    have : t = 1 - t := by
      have := congrArg Prod.snd (e1.trans e2.symm)
      simpa using this
    exact one_sub_self_fin2 t this
  · left
    have := congrArg Prod.fst (ha0 : (⟨i, t⟩ : Fin gc × Fin 2) = s0)
    simpa using this
  · left
    have := congrArg Prod.fst (hb0 : (⟨i, 1 - t⟩ : Fin gc × Fin 2) = s0)
    simpa using this
  · right
    constructor
    · have := congrArg Prod.fst (hap : (⟨i, t⟩ : Fin gc × Fin 2) = pa)
      simpa using this
    · have := congrArg Prod.fst (hbp : (⟨i, 1 - t⟩ : Fin gc × Fin 2) = pb)
      simpa using this


/-- Two weight-2 variables with a common slot `s0` have their private slot well-defined. -/
theorem three_share_private_slot {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) {x : Fin n}
    {s0 : Fin gc × Fin 2}
    (hx : (slotOcc p x).card = 2) (hxs : slotHas p x s0) :
    ∃ px : Fin gc × Fin 2, px ≠ s0 ∧ slotOcc p x = {s0, px} := by
  obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hx
  have hxmem : s0 ∈ slotOcc p x := (mem_slotOcc p x s0).mpr hxs
  rw [heq, Finset.mem_insert, Finset.mem_singleton] at hxmem
  rcases hxmem with e | e
  · refine ⟨v, ?_, ?_⟩
    · intro h; exact huv (e.symm.trans h.symm)
    · rw [heq, e, Finset.pair_comm]
  · refine ⟨u, ?_, ?_⟩
    · intro h; exact huv (h.trans e)
    · rw [heq, e, Finset.pair_comm]

/-- **Three-sharing dichotomy.**  Three weight-2 variables `a,b,c` sharing slot `s0` have private
slots `pa,pb,pc` (each distinct from `s0`) with `slotOcc` `{s0,·}`; and for every pair the opposition
gate is either `s0.1` or the (common) private gate of the pair. -/
theorem three_share_private_gates {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (slotOcc p a).card = 2) (hb : (slotOcc p b).card = 2) (hc : (slotOcc p c).card = 2)
    (s0 : Fin gc × Fin 2) (hsa : slotHas p a s0) (hsb : slotHas p b s0) (hsc : slotHas p c s0) :
    ∃ pa pb pc : Fin gc × Fin 2, pa ≠ s0 ∧ pb ≠ s0 ∧ pc ≠ s0 ∧
      slotOcc p a = {s0, pa} ∧ slotOcc p b = {s0, pb} ∧ slotOcc p c = {s0, pc} ∧
      (∀ i : Fin gc, (p.lines i).op = GateOp.and →
        ((a ∈ ovars p (argW p i 0) ∧ b ∈ ovars p (argW p i 1)) ∨
         (a ∈ ovars p (argW p i 1) ∧ b ∈ ovars p (argW p i 0))) →
        i = s0.1 ∨ (i = pa.1 ∧ i = pb.1)) ∧
      (∀ i : Fin gc, (p.lines i).op = GateOp.and →
        ((a ∈ ovars p (argW p i 0) ∧ c ∈ ovars p (argW p i 1)) ∨
         (a ∈ ovars p (argW p i 1) ∧ c ∈ ovars p (argW p i 0))) →
        i = s0.1 ∨ (i = pa.1 ∧ i = pc.1)) ∧
      (∀ i : Fin gc, (p.lines i).op = GateOp.and →
        ((b ∈ ovars p (argW p i 0) ∧ c ∈ ovars p (argW p i 1)) ∨
         (b ∈ ovars p (argW p i 1) ∧ c ∈ ovars p (argW p i 0))) →
        i = s0.1 ∨ (i = pb.1 ∧ i = pc.1)) := by
  obtain ⟨pa, hpane, hsa'⟩ := three_share_private_slot p ha hsa
  obtain ⟨pb, hpbne, hsb'⟩ := three_share_private_slot p hb hsb
  obtain ⟨pc, hpcne, hsc'⟩ := three_share_private_slot p hc hsc
  refine ⟨pa, pb, pc, hpane, hpbne, hpcne, hsa', hsb', hsc', ?_, ?_, ?_⟩
  · intro i hiand hopp
    exact opposite_gate_classification p o hcomp hab ha hb s0 pa pb hpane hpbne hsa' hsb' i hiand hopp
  · intro i hiand hopp
    exact opposite_gate_classification p o hcomp hac ha hc s0 pa pc hpane hpcne hsa' hsc' i hiand hopp
  · intro i hiand hopp
    exact opposite_gate_classification p o hcomp hbc hb hc s0 pb pc hpbne hpcne hsb' hsc' i hiand hopp


/-! ### The `hno3` reduction to the sound local residual `PartnerCore2`

Paragraph (v)'s crux "no `∧`-slot carries three weight-2 variables" reduces to the local statement
`PartnerCore2`: a weight-2 variable `a` occupying *both* argument slots of an `∧`-gate `g` (its only
two slots) has **at most one** weight-2 partner at each of its slots.  Combining
`three_share_forces_both` (three-sharing forces such a both-arguments variable `x`) with the two other
sharing variables both becoming partners of `x` at the shared slot gives a contradiction, hence
`hno3`, hence `slotMat_p_le`.  (The earlier, *false* zero-partner version `PartnerCore` was removed;
see the correction note below.) -/

theorem contains_propagation {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hov : ovars p o = ∅)
    {I J : Finset (Fin n)}
    (hleaf : ∀ i : Fin gc, Sum.inr i ∈ oleaves p o →
      pval p (Wire.gate i) (bIndicator I) = true → pval p (Wire.gate i) (bIndicator J) = true) :
    Contains (pval p o) I → Contains (pval p o) J := by
  intro hc
  rw [Contains] at hc ⊢
  obtain ⟨i, hi, hval⟩ := (pval_output_iff p o hov _).mp hc
  exact (pval_output_iff p o hov _).mpr ⟨i, hi, hleaf i hi hval⟩

/-- A weight-2 variable occupying both arguments of `∧`-gate `g` has exactly those two slots. -/
theorem slotOcc_both_eq {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    {a : Fin n} (hand : (p.lines g).op = GateOp.and)
    (h0 : a ∈ ovars p (argW p g 0)) (h1 : a ∈ ovars p (argW p g 1))
    (ha2 : (slotOcc p a).card = 2) :
    slotOcc p a = {(⟨g, 0⟩ : Fin gc × Fin 2), ⟨g, 1⟩} := by
  have hm0 : (⟨g,0⟩ : Fin gc × Fin 2) ∈ slotOcc p a := (mem_slotOcc p a _).mpr ⟨hand, h0⟩
  have hm1 : (⟨g,1⟩ : Fin gc × Fin 2) ∈ slotOcc p a := (mem_slotOcc p a _).mpr ⟨hand, h1⟩
  have hne : (⟨g,0⟩ : Fin gc × Fin 2) ≠ ⟨g,1⟩ := by simp
  have hsub : ({(⟨g,0⟩ : Fin gc × Fin 2), ⟨g,1⟩}) ⊆ slotOcc p a := by
    intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exacts [hm0, hm1]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, ha2])).symm ▸ rfl

theorem output_leaf_false_at_x {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {x : Fin n} (L : Fin gc) (hL : Sum.inr L ∈ oleaves p o) :
    pval p (Wire.gate L) (bIndicator ({x} : Finset (Fin n))) = false := by
  by_contra h
  have htrue : pval p (Wire.gate L) (bIndicator ({x} : Finset (Fin n))) = true := by
    cases hv : pval p (Wire.gate L) (bIndicator ({x} : Finset (Fin n))) <;> simp_all
  have hout := output_true_of_orleaf p o L _ hL htrue
  rw [hcomp, threshold_two_one hn x] at hout
  exact absurd hout (by simp)

/-- An `∧`-gate with `x` in both arguments is `true` at every indicator set `I ∋ x`. -/
theorem gate_g_true_at_x {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (hand : (p.lines g).op = GateOp.and) {x : Fin n}
    (h0 : x ∈ ovars p (argW p g 0)) (h1 : x ∈ ovars p (argW p g 1))
    (I : Finset (Fin n)) (hxI : x ∈ I) :
    pval p (Wire.gate g) (bIndicator I) = true := by
  rw [pval_gate_and p g hand, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · have := pval_true_of_mem p (argW p g 0) x (bIndicator I) h0 (by rw [bIndicator_apply]; exact decide_eq_true hxI)
    simpa using this
  · have := pval_true_of_mem p (argW p g 1) x (bIndicator I) h1 (by rw [bIndicator_apply]; exact decide_eq_true hxI)
    simpa using this

/-! ### Structural engines closing the "both-arguments" sub-case of paragraph (v)

Paragraph (v)'s residual (`hno3`, "no `∧`-slot carries three weight-2 variables") splits, via
`three_share_forces_both`, into a both-arguments variable `a` (occupying both args of the shared gate
`g`) together with two partners.  We record the clean, proven part: if a weight-2 variable `a`
occupies both arguments of `g`, then any *other* weight-2 variable occupying both arguments of `g` is
a twin of `a` — impossible.  Hence any partner of `a` shares at most one argument slot of `g`, and by
`opposition_gate_eq` the opposition of `a` with that partner is realized *inside* `g` itself. -/

/-- Two weight-2 variables both occupying both arguments of one `∧`-gate would be twins
(`slotOcc` both equal to the gate's two slots), contradicting `twins_impossible`. -/
theorem twin_of_both_args {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {x z : Fin n} (hxz : x ≠ z) (g : Fin gc)
    (hand : (p.lines g).op = GateOp.and)
    (hx0 : x ∈ ovars p (argW p g 0)) (hx1 : x ∈ ovars p (argW p g 1))
    (hx2 : (slotOcc p x).card = 2)
    (hz0 : z ∈ ovars p (argW p g 0)) (hz1 : z ∈ ovars p (argW p g 1))
    (hz2 : (slotOcc p z).card = 2) : False := by
  have hx := slotOcc_both_eq p g hand hx0 hx1 hx2
  have hz := slotOcc_both_eq p g hand hz0 hz1 hz2
  exact twins_impossible p o hn hcomp hxz (by rw [hx, hz])

/-- **The opposition gate of a both-arguments variable is the shared gate.**  If `a` occupies both
arguments of `g` (and `a` is weight-2), then any `∧`-gate `i` in which `a` and `b` appear in opposite
argument slots must satisfy `i = g`. -/
theorem opposition_gate_eq {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    {a b : Fin n} (g : Fin gc)
    (hand : (p.lines g).op = GateOp.and)
    (h0 : a ∈ ovars p (argW p g 0)) (h1 : a ∈ ovars p (argW p g 1))
    (ha2 : (slotOcc p a).card = 2)
    (i : Fin gc) (hiand : (p.lines i).op = GateOp.and)
    (hopp : (a ∈ ovars p (argW p i 0) ∧ b ∈ ovars p (argW p i 1)) ∨
            (a ∈ ovars p (argW p i 1) ∧ b ∈ ovars p (argW p i 0))) :
    i = g := by
  obtain ⟨t, hxt, _⟩ :
      ∃ t : Fin 2, a ∈ ovars p (argW p i t) ∧ b ∈ ovars p (argW p i (1 - t)) := by
    rcases hopp with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨0, h, by simpa using h'⟩
    · exact ⟨1, h, by simpa using h'⟩
  have ha_slot : (⟨i, t⟩ : Fin gc × Fin 2) ∈ slotOcc p a := (mem_slotOcc p a _).mpr ⟨hiand, hxt⟩
  have heq := slotOcc_both_eq p g hand h0 h1 ha2
  rw [heq, Finset.mem_insert, Finset.mem_singleton] at ha_slot
  rcases ha_slot with e | e
  · exact congrArg Prod.fst e
  · exact congrArg Prod.fst e

/-- **Case A of the both-arguments sub-case.**  If a weight-2 variable `a` occupies both arguments of
`g`, a weight-2 variable `b` shares a slot `s` of `a`, and `b` also lies in the sibling argument of
`s`, then `b` occupies both arguments of `g`, so `b` is a twin of `a` — contradiction. -/
theorem partner_sibling_contra {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {a b : Fin n} (hab : a ≠ b) (g : Fin gc)
    (hand : (p.lines g).op = GateOp.and)
    (h0 : a ∈ ovars p (argW p g 0)) (h1 : a ∈ ovars p (argW p g 1))
    (ha2 : (slotOcc p a).card = 2) (hb2 : (slotOcc p b).card = 2)
    {k : Fin 2} (hbk : b ∈ ovars p (argW p g k))
    (hbsib : b ∈ ovars p (argW p g (1 - k))) : False := by
  have hb0 : b ∈ ovars p (argW p g 0) := by
    fin_cases k <;> simp_all
  have hb1 : b ∈ ovars p (argW p g 1) := by
    fin_cases k <;> simp_all
  exact twin_of_both_args p o hn hcomp hab.symm g hand hb0 hb1 hb2 h0 h1 ha2

/-! ### The `hno3` reduction, corrected: the sound local residual `PartnerCore2`

*Correction note.*  An earlier residual `PartnerCore` claimed a both-arguments weight-2 variable has
**no** weight-2 partner at all.  That statement is **false** even for genuine `T_n^2` circuits: the
`n = 4` circuit with `∧`-gates `x₃·x₃`, `x₂·x₁`, `(u₁∨x₁∨x₂∨x₃)·u₀` (output `u₂ ∨ u₁`, where `uᵢ`
is gate `i`) computes `T_4^2`, has variable `x₀` in both arguments of gate `0`, and variable `x₃`
weight-2 sharing slot `(0,0)` with it.  The correct, genuinely `T_n^2`-semantic local statement is the
weaker `PartnerCore2`: at most **one** weight-2 variable shares any slot with a both-arguments variable.

The reduction is purely structural: `three_share_forces_both` yields, from three weight-2 variables
sharing `s0`, one variable `x` occupying both arguments of `s0.1`.  The other two sharing variables are
then *both* weight-2 partners of `x` at slot `s0`, contradicting `PartnerCore2`. -/

/-- **Sound local residual of paragraph (v).**  A weight-2 variable `a` occupying both argument slots
of an `∧`-gate `g` has at most one weight-2 variable sharing a slot with it.  (Stated slot-locally: no
slot of `a` carries two *distinct* other weight-2 partners `b, c`.)  This is the genuinely
`T_n^2`-semantic input; the prime-implicant argument (Lemma 2(iii)) is what rules out two partners. -/
def PartnerCore2 {gc : ℕ} (p : Cslib.Circuits.Program signature n gc) : Prop :=
  ∀ (g : Fin gc) (a b c : Fin n),
    (p.lines g).op = GateOp.and → a ≠ b → a ≠ c → b ≠ c →
    a ∈ ovars p (argW p g 0) → a ∈ ovars p (argW p g 1) →
    (slotOcc p a).card = 2 → (slotOcc p b).card = 2 → (slotOcc p c).card = 2 →
    ∀ (s : Fin gc × Fin 2), slotHas p a s → slotHas p b s → slotHas p c s → False

/-- **`hno3` follows from `PartnerCore2`.**  Three weight-2 variables sharing a slot force, via
`three_share_forces_both`, one of them (`x`) to occupy both arguments of the shared gate; the other two
are then distinct weight-2 partners of `x` at the shared slot, contradicting `PartnerCore2`. -/
theorem no_three_share_of_partner2 {gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    (hpartner : PartnerCore2 p) :
    ∀ (sl : Fin (gc*2)) (a b c : Fin n), a ≠ b → a ≠ c → b ≠ c →
      (slotOcc p a).card = 2 → (slotOcc p b).card = 2 → (slotOcc p c).card = 2 →
      ¬ (slotHas p a ((finProdFinEquiv (m := gc) (n := 2)).symm sl) ∧
         slotHas p b ((finProdFinEquiv (m := gc) (n := 2)).symm sl) ∧
         slotHas p c ((finProdFinEquiv (m := gc) (n := 2)).symm sl)) := by
  intro sl a b c hab hac hbc ha hb hc hsh
  obtain ⟨hsa, hsb, hsc⟩ := hsh
  set s0 : Fin gc × Fin 2 := (finProdFinEquiv (m := gc) (n := 2)).symm sl with hs0
  obtain ⟨x, hxmem, px, _hpxne, hxocc, hpxsib⟩ :=
    three_share_forces_both p o hn hcomp hab hac hbc ha hb hc s0 hsa hsb hsc
  have hxabc : x = a ∨ x = b ∨ x = c := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hxmem
  have hs0mem : s0 ∈ slotOcc p x := by rw [hxocc]; exact Finset.mem_insert_self _ _
  have hs0has : slotHas p x s0 := (mem_slotOcc p x s0).mp hs0mem
  have hand : (p.lines s0.1).op = GateOp.and := hs0has.1
  have hx_arg : x ∈ ovars p (argW p s0.1 s0.2) := hs0has.2
  have hpxmem : px ∈ slotOcc p x := by
    rw [hxocc]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self px)
  have hpxhas : slotHas p x (s0.1, 1 - s0.2) := by
    rw [← hpxsib]; exact (mem_slotOcc p x px).mp hpxmem
  have hboth : ∀ t : Fin 2, x ∈ ovars p (argW p s0.1 t) :=
    mem_both_of_mem_compl p hx_arg hpxhas.2
  have hx2 : (slotOcc p x).card = 2 := by
    rcases hxabc with rfl | rfl | rfl; exacts [ha, hb, hc]
  -- the two other sharing variables are both partners of `x` at `s0`
  have hz : ∃ z w : Fin n, z ≠ x ∧ w ≠ x ∧ z ≠ w ∧
      (slotOcc p z).card = 2 ∧ (slotOcc p w).card = 2 ∧
      slotHas p z s0 ∧ slotHas p w s0 := by
    rcases hxabc with rfl | rfl | rfl
    · -- x = a; partners b, c
      exact ⟨b, c, hab.symm, hac.symm, hbc, hb, hc, hsb, hsc⟩
    · -- x = b; partners a, c
      exact ⟨a, c, hab, hbc.symm, hac, ha, hc, hsa, hsc⟩
    · -- x = c; partners a, b
      exact ⟨a, b, hac, hbc, hab, ha, hb, hsa, hsb⟩
  obtain ⟨z, w, hzx, hwx, hzw, hz2, hw2, hzs, hws⟩ := hz
  exact hpartner s0.1 x z w hand hzx.symm hwx.symm hzw (hboth 0) (hboth 1) hx2 hz2 hw2 s0 hs0has hzs hws

/-- **Capstone from `PartnerCore2`: `p ≤ 2L − q`.**  Composing the corrected `hno3` reduction with the
counting core `slotMat_p_le`, the paper's paragraph-(v)/(vi) count `p ≤ 2L − q` on `Aᵀ = slotMat`
follows from the sound local statement `PartnerCore2`. -/
theorem slotMat_p_le_of_partner2 {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (h2 : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) (hpartner : PartnerCore2 p) :
    (ThreshMon.Lin.Circuit.Counting.weight2Rows (slotMat p)).card
      ≤ 2 * andCard p - (ThreshMon.Lin.Circuit.lightRows (slotMat p)).card :=
  slotMat_p_le p o h2 hcomp (no_three_share_of_partner2 p o h2 hcomp hpartner)


/-! ### implicants of `∧`-gate outputs

A variable `x_j` can be an implicant of the output of an `∧`-gate only if it enters **both** argument
sums of *some* `∧`-gate directly (i.e. occupies both argument slots).  This is the engine the detailed
proof of paragraph (v) uses to close the `|σ| = 1` case: a weight-`2` variable
whose two slots lie in *different* gates is then an implicant of no `∧`-gate, so the output is `false`
at the weight-`1` input `{j}`. -/

/-- One descent step: a `true` argument sum at `{j}` either contains `j` directly, or has an `∧`-gate
leaf (smaller index) whose output contains `x_j`. -/
theorem arg_step {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n)
    (g : Fin gc) (t : Fin 2)
    (hw : pval p (argW p g t) (bIndicator ({j} : Finset (Fin n))) = true) :
    j ∈ ovars p (argW p g t) ∨
      ∃ m : Fin gc, m.val < g.val ∧ (p.lines m).op = GateOp.and ∧
        Contains (pval p (Wire.gate m)) ({j} : Finset (Fin n)) := by
  obtain ⟨L, hL, hval⟩ := (expand p (argW p g t) _).mp hw
  rcases L with u | m
  · left
    have hu : u ∈ ({j} : Finset (Fin n)) := by simpa [leafFun, bIndicator_apply] using hval
    rw [Finset.mem_singleton] at hu; rw [← hu]
    exact (mem_ovars p (argW p g t) u).mpr hL
  · right
    have hlt : m.val < wIdx (argW p g t) := oleaves_inr_lt p (argW p g t) m hL
    have hle : wIdx (argW p g t) ≤ g.val := by
      fin_cases t
      · simpa [argW_zero] using wIdx_arg0_le p g
      · simpa [argW_one] using wIdx_arg1_le p g
    exact ⟨m, by omega, oleaves_inr_is_and p (argW p g t) m hL, hval⟩

/--  If `x_j` is an implicant of the output of an `∧`-gate, then `x_j`
occupies both argument slots of some `∧`-gate. -/
theorem implicant_both_exists {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n) :
    ∀ i : Fin gc, (p.lines i).op = GateOp.and →
      Contains (pval p (Wire.gate i)) ({j} : Finset (Fin n)) →
      ∃ k : Fin gc, slotHas p j (⟨k,0⟩ : Fin gc × Fin 2) ∧ slotHas p j (⟨k,1⟩ : Fin gc × Fin 2) := by
  intro i
  have key : ∀ v : ℕ, ∀ (i : Fin gc), i.val = v → (p.lines i).op = GateOp.and →
      Contains (pval p (Wire.gate i)) ({j} : Finset (Fin n)) →
      ∃ k : Fin gc, slotHas p j (⟨k,0⟩ : Fin gc × Fin 2) ∧ slotHas p j (⟨k,1⟩ : Fin gc × Fin 2) := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro i hiv hand hc
      have h0 : pval p (argW p i 0) (bIndicator ({j} : Finset (Fin n))) = true := by
        have h := hc; rw [Contains, pval_gate_and p i hand, Bool.and_eq_true] at h; exact h.1
      have h1 : pval p (argW p i 1) (bIndicator ({j} : Finset (Fin n))) = true := by
        have h := hc; rw [Contains, pval_gate_and p i hand, Bool.and_eq_true] at h; exact h.2
      have hs0 := arg_step p j i 0 h0
      have hs1 := arg_step p j i 1 h1
      rcases hs0 with hdir0 | ⟨m, hmlt, handm, hcm⟩
      · rcases hs1 with hdir1 | ⟨m, hmlt, handm, hcm⟩
        · exact ⟨i, ⟨hand, hdir0⟩, ⟨hand, hdir1⟩⟩
        · exact ih m.val (by omega) m rfl handm hcm
      · exact ih m.val (by omega) m rfl handm hcm
  exact key i.val i rfl

/--  If `x_j` occupies no pair of opposite slots of a single `∧`-gate,
then every `∧`-gate output is `false` at the weight-`1` input `{j}`. -/
theorem and_gate_false_of_no_both {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) {j : Fin n}
    (hno : ¬ ∃ k : Fin gc, slotHas p j (⟨k,0⟩ : Fin gc × Fin 2) ∧ slotHas p j (⟨k,1⟩ : Fin gc × Fin 2)) :
    ∀ i : Fin gc, (p.lines i).op = GateOp.and →
      pval p (Wire.gate i) (bIndicator ({j} : Finset (Fin n))) = false := by
  intro i hand
  by_contra h
  have htrue : pval p (Wire.gate i) (bIndicator ({j} : Finset (Fin n))) = true := by
    cases hv : pval p (Wire.gate i) (bIndicator ({j} : Finset (Fin n))) <;> simp_all
  exact hno (implicant_both_exists p j i hand htrue)

/-- **The output is `false` at `{j}`** when `x_j` occupies no opposite slot pair of a single
`∧`-gate.  (So a weight-`2` variable split over two distinct gates can never be an implicant of the
`T_n^2` output along with a partner.) -/
theorem output_false_of_no_both {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) {j : Fin n}
    (hno : ¬ ∃ k : Fin gc, slotHas p j (⟨k,0⟩ : Fin gc × Fin 2) ∧ slotHas p j (⟨k,1⟩ : Fin gc × Fin 2)) :
    pval p o (bIndicator ({j} : Finset (Fin n))) = false := by
  have hov : ovars p o = ∅ := ovars_output_empty p o hn hcomp
  by_contra h
  have htrue : pval p o (bIndicator ({j} : Finset (Fin n))) = true := by
    cases hv : pval p o (bIndicator ({j} : Finset (Fin n))) <;> simp_all
  obtain ⟨i, hi, hval⟩ := (pval_output_iff p o hov _).mp htrue
  have hand : (p.lines i).op = GateOp.and := oleaves_inr_is_and p o i hi
  have hf := and_gate_false_of_no_both p hno i hand
  rw [hf] at hval; exact absurd hval (by simp)

/-- If `x_j` has weight `2` and its two slots lie in two *distinct* gates, then `x_j` occupies no
opposite slot pair of a single `∧`-gate. -/
theorem no_both_of_two_gate_slots {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    {j : Fin n} {g1 g2 : Fin gc} (hgg : g1 ≠ g2)
    (h1 : (⟨g1,0⟩ : Fin gc × Fin 2) ∈ slotOcc p j ∨ (⟨g1,1⟩ : Fin gc × Fin 2) ∈ slotOcc p j)
    (h2 : (⟨g2,0⟩ : Fin gc × Fin 2) ∈ slotOcc p j ∨ (⟨g2,1⟩ : Fin gc × Fin 2) ∈ slotOcc p j)
    (hcard : (slotOcc p j).card = 2) :
    ¬ ∃ k : Fin gc, slotHas p j (⟨k,0⟩ : Fin gc × Fin 2) ∧ slotHas p j (⟨k,1⟩ : Fin gc × Fin 2) := by
  rintro ⟨k, hk0, hk1⟩
  have hm0 : (⟨k,0⟩ : Fin gc × Fin 2) ∈ slotOcc p j := (mem_slotOcc p j _).mpr hk0
  have hm1 : (⟨k,1⟩ : Fin gc × Fin 2) ∈ slotOcc p j := (mem_slotOcc p j _).mpr hk1
  have hne : (⟨k,0⟩ : Fin gc × Fin 2) ≠ ⟨k,1⟩ := by simp
  have hsub : ({(⟨k,0⟩ : Fin gc × Fin 2), ⟨k,1⟩}) ⊆ slotOcc p j := by
    intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exacts [hm0, hm1]
  have heq : slotOcc p j = {(⟨k,0⟩ : Fin gc × Fin 2), ⟨k,1⟩} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hcard]) |>.symm ▸ rfl
  have gis : ∀ (gg : Fin gc), (⟨gg,0⟩ : Fin gc × Fin 2) ∈ slotOcc p j ∨
      (⟨gg,1⟩ : Fin gc × Fin 2) ∈ slotOcc p j → gg = k := by
    intro gg hg
    rcases hg with h | h
    · rw [heq] at h; rcases Finset.mem_insert.mp h with e | e
      · exact (Prod.ext_iff.mp e).1
      · rw [Finset.mem_singleton] at e; exact absurd e (by simp)
    · rw [heq] at h; rcases Finset.mem_insert.mp h with e | e
      · exact absurd e (by simp)
      · rw [Finset.mem_singleton] at e; exact (Prod.ext_iff.mp e).1
  exact hgg (by rw [gis g1 h1, gis g2 h2])


/-! ### Closing the "three distinct private gates" sub-case of paragraph (v), and the reduction of
`PartnerCore2` to the Case I

The detailed proof (paragraph v) shows `r ≤ 2` for `|σ| = 1` by a case analysis.
We formalise the clean half faithfully: if two weight-`2` variables `z, wv` share a slot `s0` and their
private slots lie in gates `s0.1`, `pz.1`, `pw.1` that are pairwise **distinct**, then no `∧`-gate is
true at `{z,wv}`, so the output is `false` there — contradicting `T_n^2` (which is `true` on all
weight-`2` inputs).  This is Case II / distinct-gates count `r ≤ a+c`, discharged
structurally.

What remains is exactly **Case I**: two partners `b, c` of the both-arguments variable `x`
that are opposite arguments of a *common* `∧`-gate `h ≠ g` (its `g_{k,0}`, `g_{k,1}`).  This is the
prime-implicant step (`Lemma 2(iii)`); it is isolated as `PartnerCore3`. -/

/-- One descent step: an OR wire `argW g t` true at `{z,wv}` whose `∧`-gate leaves (below `g`) are all
`false` contains `z` or `wv` directly. -/
theorem arg_step2 {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) {z wv : Fin n}
    (g : Fin gc) (t : Fin 2)
    (hw : pval p (argW p g t) (bIndicator ({z, wv} : Finset (Fin n))) = true)
    (hsmall : ∀ m : Fin gc, m.val < g.val → (p.lines m).op = GateOp.and →
      pval p (Wire.gate m) (bIndicator ({z, wv} : Finset (Fin n))) = false) :
    z ∈ ovars p (argW p g t) ∨ wv ∈ ovars p (argW p g t) := by
  obtain ⟨L, hL, hval⟩ := (expand p (argW p g t) _).mp hw
  rcases L with u | m
  · have hu : u ∈ ({z, wv} : Finset (Fin n)) := by simpa [leafFun, bIndicator_apply] using hval
    rcases Finset.mem_insert.mp hu with e | e
    · left; rw [← e]; exact (mem_ovars p (argW p g t) u).mpr hL
    · right; rw [Finset.mem_singleton] at e; rw [← e]; exact (mem_ovars p (argW p g t) u).mpr hL
  · exfalso
    have hlt : m.val < wIdx (argW p g t) := oleaves_inr_lt p (argW p g t) m hL
    have hle : wIdx (argW p g t) ≤ g.val := by
      fin_cases t
      · simpa [argW_zero] using wIdx_arg0_le p g
      · simpa [argW_one] using wIdx_arg1_le p g
    have handm : (p.lines m).op = GateOp.and := oleaves_inr_is_and p (argW p g t) m hL
    have hmf := hsmall m (by omega) handm
    have : leafFun p (Sum.inr m) (bIndicator ({z, wv} : Finset (Fin n))) = false := hmf
    rw [this] at hval; exact absurd hval (by simp)

theorem pair_uniq_three {n gc : ℕ} {s0 pz pw : Fin gc × Fin 2}
    (h01 : s0.1 ≠ pz.1) (h02 : s0.1 ≠ pw.1) (h12 : pz.1 ≠ pw.1)
    {a b : Fin gc × Fin 2}
    (ha : a = s0 ∨ a = pz ∨ a = pw) (hb : b = s0 ∨ b = pz ∨ b = pw) (ham : a.1 = b.1) : a = b := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · rfl
  · exact absurd ham h01
  · exact absurd ham h02
  · exact absurd ham (Ne.symm h01)
  · rfl
  · exact absurd ham h12
  · exact absurd ham (Ne.symm h02)
  · exact absurd ham (Ne.symm h12)
  · rfl

theorem three_gate_slot_contra {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    {z wv : Fin n} {s0 pz pw : Fin gc × Fin 2}
    (hzs : slotOcc p z = {s0, pz}) (hws : slotOcc p wv = {s0, pw})
    (h01 : s0.1 ≠ pz.1) (h02 : s0.1 ≠ pw.1) (h12 : pz.1 ≠ pw.1)
    {m : Fin gc} (hand : (p.lines m).op = GateOp.and)
    (h0 : z ∈ ovars p (argW p m 0) ∨ wv ∈ ovars p (argW p m 0))
    (h1 : z ∈ ovars p (argW p m 1) ∨ wv ∈ ovars p (argW p m 1)) : False := by
  have slotfst : ∀ {t : Fin 2}, (z ∈ ovars p (argW p m t) ∨ wv ∈ ovars p (argW p m t)) →
      ((⟨m,t⟩ : Fin gc × Fin 2) = s0 ∨ (⟨m,t⟩ : Fin gc × Fin 2) = pz ∨ (⟨m,t⟩ : Fin gc × Fin 2) = pw) := by
    intro t h
    rcases h with h | h
    · have hmem' : (⟨m,t⟩ : Fin gc × Fin 2) ∈ slotOcc p z := (mem_slotOcc p z _).mpr ⟨hand, h⟩
      rw [hzs, Finset.mem_insert, Finset.mem_singleton] at hmem'
      rcases hmem' with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · have hmem' : (⟨m,t⟩ : Fin gc × Fin 2) ∈ slotOcc p wv := (mem_slotOcc p wv _).mpr ⟨hand, h⟩
      rw [hws, Finset.mem_insert, Finset.mem_singleton] at hmem'
      rcases hmem' with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
  have e0 := slotfst (t := 0) h0
  have e1 := slotfst (t := 1) h1
  have fst : ((⟨m,(0:Fin 2)⟩ : Fin gc × Fin 2)).1 = ((⟨m,(1:Fin 2)⟩ : Fin gc × Fin 2)).1 := rfl
  have eq01 := pair_uniq_three (n:=n) h01 h02 h12 e0 e1 fst
  exact absurd eq01 (by simp)

theorem and_gate_false_three {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    {z wv : Fin n} {s0 pz pw : Fin gc × Fin 2}
    (hzs : slotOcc p z = {s0, pz}) (hws : slotOcc p wv = {s0, pw})
    (h01 : s0.1 ≠ pz.1) (h02 : s0.1 ≠ pw.1) (h12 : pz.1 ≠ pw.1) :
    ∀ m : Fin gc, (p.lines m).op = GateOp.and →
      pval p (Wire.gate m) (bIndicator ({z, wv} : Finset (Fin n))) = false := by
  have key : ∀ v : ℕ, ∀ (m : Fin gc), m.val = v → (p.lines m).op = GateOp.and →
      pval p (Wire.gate m) (bIndicator ({z, wv} : Finset (Fin n))) = false := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro m hmv hand
      by_contra hc
      have htrue : pval p (Wire.gate m) (bIndicator ({z, wv} : Finset (Fin n))) = true := by
        cases hv : pval p (Wire.gate m) (bIndicator ({z,wv})) <;> simp_all
      have h0 : pval p (argW p m 0) (bIndicator ({z,wv})) = true := by
        have h := htrue; rw [pval_gate_and p m hand, Bool.and_eq_true] at h; exact h.1
      have h1 : pval p (argW p m 1) (bIndicator ({z,wv})) = true := by
        have h := htrue; rw [pval_gate_and p m hand, Bool.and_eq_true] at h; exact h.2
      have s0' := arg_step2 p m 0 h0 (by
        intro mm hlt handm; exact ih mm.val (by rw [hmv] at hlt; exact hlt) mm rfl handm)
      have s1' := arg_step2 p m 1 h1 (by
        intro mm hlt handm; exact ih mm.val (by rw [hmv] at hlt; exact hlt) mm rfl handm)
      exact three_gate_slot_contra p hzs hws h01 h02 h12 hand s0' s1'
  intro m hand; exact key m.val m rfl hand

theorem output_false_three {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {z wv : Fin n} {s0 pz pw : Fin gc × Fin 2}
    (hzs : slotOcc p z = {s0, pz}) (hws : slotOcc p wv = {s0, pw})
    (h01 : s0.1 ≠ pz.1) (h02 : s0.1 ≠ pw.1) (h12 : pz.1 ≠ pw.1) :
    pval p o (bIndicator ({z, wv} : Finset (Fin n))) = false := by
  have hov : ovars p o = ∅ := ovars_output_empty p o hn hcomp
  by_contra h
  have htrue : pval p o (bIndicator ({z, wv} : Finset (Fin n))) = true := by
    cases hv : pval p o (bIndicator ({z,wv})) <;> simp_all
  obtain ⟨i, hi, hval⟩ := (pval_output_iff p o hov _).mp htrue
  have hand : (p.lines i).op = GateOp.and := oleaves_inr_is_and p o i hi
  have := and_gate_false_three p hzs hws h01 h02 h12 i hand
  rw [this] at hval; exact absurd hval (by simp)

theorem pair_eq_gate_pair {n gc : ℕ} {g : Fin gc} (a b : Fin 2) (h : a ≠ b) :
    ({(⟨g,a⟩ : Fin gc × Fin 2), ⟨g,b⟩} : Finset (Fin gc × Fin 2))
      = {(⟨g,0⟩ : Fin gc × Fin 2), ⟨g,1⟩} := by
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl h
  · rfl
  · rw [Finset.pair_comm]
  · exact absurd rfl h

theorem slotOcc_eq_gate_pair {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) {y : Fin n}
    {g : Fin gc} {s py : Fin gc × Fin 2} (hsg : s.1 = g) (hpyg : py.1 = g) (hpne : py ≠ s)
    (hocc : slotOcc p y = {s, py}) :
    slotOcc p y = {(⟨g,0⟩ : Fin gc × Fin 2), ⟨g,1⟩} := by
  rw [hocc]
  have hs : s = (⟨g, s.2⟩ : Fin gc × Fin 2) := Prod.ext hsg rfl
  have hp : py = (⟨g, py.2⟩ : Fin gc × Fin 2) := Prod.ext hpyg rfl
  rw [hs, hp, pair_eq_gate_pair (n:=n) (gc:=gc) s.2 py.2 (by intro h; exact hpne (by rw [hp, hs, h]))]

/-- **Case I**: partners `b, c` of a both-arguments variable at gate `g` are opposite
arguments of a common `∧`-gate `h ≠ g`. -/
def OppositeElsewhere {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (g : Fin gc)
    (b c : Fin n) : Prop :=
  ∃ h : Fin gc, h ≠ g ∧ (p.lines h).op = GateOp.and ∧
    ((b ∈ ovars p (argW p h 0) ∧ c ∈ ovars p (argW p h 1)) ∨
     (b ∈ ovars p (argW p h 1) ∧ c ∈ ovars p (argW p h 0)))

/-- **Reduction of the local residual to Case I.**  If two distinct weight-`2` partners `b, c` of a
both-arguments variable `x` (all sharing a slot `s` of `g`) are *not* opposite in a common gate `h ≠ g`,
then the output is `false` at `{b,c}` (three distinct private gates), contradicting `T_n^2`.  Hence the
only surviving configuration is exactly  Case I (`OppositeElsewhere`). -/
theorem partner_of_no_opposite_false {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {g : Fin gc} {x b c : Fin n} {s : Fin gc × Fin 2}
    (hand : (p.lines g).op = GateOp.and) (hsg : s.1 = g)
    (hx0 : x ∈ ovars p (argW p g 0)) (hx1 : x ∈ ovars p (argW p g 1)) (hx2 : (slotOcc p x).card = 2)
    (hbx : b ≠ x) (hcx : c ≠ x) (hbc : b ≠ c)
    (hb2 : (slotOcc p b).card = 2) (hc2 : (slotOcc p c).card = 2)
    (hbs : slotHas p b s) (hcs : slotHas p c s)
    (hno : ¬ OppositeElsewhere p g b c) : False := by
  classical
  have hxocc : slotOcc p x = {(⟨g,0⟩ : Fin gc × Fin 2), ⟨g,1⟩} := slotOcc_both_eq p g hand hx0 hx1 hx2
  have hsmem_b : s ∈ slotOcc p b := (mem_slotOcc p b s).mpr hbs
  have hsmem_c : s ∈ slotOcc p c := (mem_slotOcc p c s).mpr hcs
  obtain ⟨pb, hpbne, hbocc⟩ : ∃ pb, pb ≠ s ∧ slotOcc p b = {s, pb} := by
    obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hb2
    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hsmem_b
    rcases hsmem_b with e | e
    · exact ⟨v, fun h => huv (e.symm.trans h.symm), by rw [heq, e, Finset.pair_comm]⟩
    · exact ⟨u, fun h => huv (h.trans e), by rw [heq, e, Finset.pair_comm]⟩
  obtain ⟨pc, hpcne, hcocc⟩ : ∃ pc, pc ≠ s ∧ slotOcc p c = {s, pc} := by
    obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hc2
    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hsmem_c
    rcases hsmem_c with e | e
    · exact ⟨v, fun h => huv (e.symm.trans h.symm), by rw [heq, e, Finset.pair_comm]⟩
    · exact ⟨u, fun h => huv (h.trans e), by rw [heq, e, Finset.pair_comm]⟩
  have hpbg : pb.1 ≠ g := by
    intro h
    have hb_x : slotOcc p b = slotOcc p x := by
      have h1 := slotOcc_eq_gate_pair p hsg h hpbne hbocc
      rw [h1, hxocc]
    exact twins_impossible p o hn hcomp hbx.symm hb_x.symm
  have hpcg : pc.1 ≠ g := by
    intro h
    have hc_x : slotOcc p c = slotOcc p x := by
      have h1 := slotOcc_eq_gate_pair p hsg h hpcne hcocc
      rw [h1, hxocc]
    exact twins_impossible p o hn hcomp hcx.symm hc_x.symm
  have hpbpc : pb ≠ pc := by
    intro h; exact twins_impossible p o hn hcomp hbc (by rw [hbocc, hcocc, h])
  by_cases hEq : pb.1 = pc.1
  · apply hno
    have hpp : pb.2 ≠ pc.2 := by intro h; exact hpbpc (Prod.ext hEq h)
    have hbmem : pb ∈ slotOcc p b := by rw [hbocc]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self pb)
    have hcmem : pc ∈ slotOcc p c := by rw [hcocc]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self pc)
    have hbhas : slotHas p b pb := (mem_slotOcc p b pb).mp hbmem
    have hchas : slotHas p c pc := (mem_slotOcc p c pc).mp hcmem
    rcases pb with ⟨pbg, pbt⟩
    rcases pc with ⟨pcg, pct⟩
    simp only at hEq hpp hbhas hchas hpbg hpcg
    subst hEq
    refine ⟨pbg, hpbg, hbhas.1, ?_⟩
    have hcases : (pbt = 0 ∧ pct = 1) ∨ (pbt = 1 ∧ pct = 0) := by
      have h1 : pbt = 0 ∨ pbt = 1 := by fin_cases pbt <;> simp
      have h2 : pct = 0 ∨ pct = 1 := by fin_cases pct <;> simp
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨by simpa [argW_zero] using hbhas.2, by simpa [argW_one] using hchas.2⟩
    · right; exact ⟨by simpa [argW_one] using hbhas.2, by simpa [argW_zero] using hchas.2⟩
  · have h01 : s.1 ≠ pb.1 := by rw [hsg]; exact Ne.symm hpbg
    have h02 : s.1 ≠ pc.1 := by rw [hsg]; exact Ne.symm hpcg
    have h12 : pb.1 ≠ pc.1 := fun h => hEq h
    have hout : pval p o (bIndicator ({b, c} : Finset (Fin n))) = false :=
      output_false_three p o hn hcomp hbocc hcocc h01 h02 h12
    rw [hcomp, threshold_two_two b c hbc] at hout; exact absurd hout (by simp)

/-- **`PartnerCore2` follows from the Case-I residual `PartnerCore3`.**  `PartnerCore3` asserts no
both-arguments weight-2 variable `x` has two distinct weight-2 partners that are opposite in another
gate `h ≠ g`; combined with `partner_of_no_opposite_false` (which rules out all *other* partner
configurations) it yields `PartnerCore2`. -/
def PartnerCore3 {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) : Prop :=
  ∀ (g : Fin gc) (x b c : Fin n),
    (p.lines g).op = GateOp.and → x ≠ b → x ≠ c → b ≠ c →
    x ∈ ovars p (argW p g 0) → x ∈ ovars p (argW p g 1) →
    (slotOcc p x).card = 2 → (slotOcc p b).card = 2 → (slotOcc p c).card = 2 →
    ∀ (k : Fin 2), b ∈ ovars p (argW p g k) → c ∈ ovars p (argW p g k) →
    OppositeElsewhere p g b c → False

/-- **`PartnerCore2` from `PartnerCore3`.** -/
theorem partner2_of_partner3 {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) (h3 : PartnerCore3 p) :
    PartnerCore2 p := by
  intro g a b c hand hab hac hbc ha0 ha1 ha2 hb2 hc2 s has hbs hcs
  -- s ∈ slotOcc a = {(g,0),(g,1)}, so s.1 = g
  have hxocc : slotOcc p a = {(⟨g,0⟩ : Fin gc × Fin 2), ⟨g,1⟩} := slotOcc_both_eq p g hand ha0 ha1 ha2
  have hasmem : s ∈ slotOcc p a := (mem_slotOcc p a s).mpr has
  rw [hxocc, Finset.mem_insert, Finset.mem_singleton] at hasmem
  have hsg : s.1 = g := by
    rcases hasmem with e | e
    · rw [e]
    · rw [e]
  by_cases hopp : OppositeElsewhere p g b c
  · -- derive k : Fin 2 with s = (g,k), apply PartnerCore3
    have hsk : ∃ k : Fin 2, s = (⟨g,k⟩ : Fin gc × Fin 2) := ⟨s.2, Prod.ext hsg rfl⟩
    obtain ⟨k, hk⟩ := hsk
    apply h3 g a b c hand hab hac hbc ha0 ha1 ha2 hb2 hc2 k
    · have : s = (⟨g,k⟩ : Fin gc × Fin 2) := hk
      rw [this] at hbs; exact hbs.2
    · have : s = (⟨g,k⟩ : Fin gc × Fin 2) := hk
      rw [this] at hcs; exact hcs.2
    · exact hopp
  · exact partner_of_no_opposite_false p o hn hcomp hand hsg ha0 ha1 ha2 hab.symm hac.symm hbc hb2 hc2 hbs hcs hopp

/-- **Capstone from the Case-I residual `PartnerCore3`: `p ≤ 2L − q`.**  Composing
`partner2_of_partner3` (reducing `PartnerCore2` to Case I) with the counting core, the
paper's paragraph-(v)/(vi) count `p ≤ 2L − q` on `Aᵀ = slotMat` follows from the single Case-I
prime-implicant statement `PartnerCore3`. -/
theorem slotMat_p_le_of_partner3 {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (h2 : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) (hpartner : PartnerCore3 p) :
    (ThreshMon.Lin.Circuit.Counting.weight2Rows (slotMat p)).card
      ≤ 2 * andCard p - (ThreshMon.Lin.Circuit.lightRows (slotMat p)).card :=
  slotMat_p_le_of_partner2 p o h2 hcomp (partner2_of_partner3 p o h2 hcomp hpartner)

/-- **Case-I premise: a partner is an implicant of no `∧`-gate.**  In the Case-I configuration a
partner `b` of the both-arguments variable `x` has its two `∧`-slots in two distinct gates `g ≠ h`;
hence every `∧`-gate output is `false` at the weight-`1` input `{b}`. -/
theorem partner_gate_false {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) {b : Fin n}
    {g h : Fin gc} (hgh : g ≠ h) (hb2 : (slotOcc p b).card = 2)
    (hb_g : (⟨g,0⟩ : Fin gc × Fin 2) ∈ slotOcc p b ∨ (⟨g,1⟩ : Fin gc × Fin 2) ∈ slotOcc p b)
    (hb_h : (⟨h,0⟩ : Fin gc × Fin 2) ∈ slotOcc p b ∨ (⟨h,1⟩ : Fin gc × Fin 2) ∈ slotOcc p b) :
    ∀ m : Fin gc, (p.lines m).op = GateOp.and →
      pval p (Wire.gate m) (bIndicator ({b} : Finset (Fin n))) = false :=
  and_gate_false_of_no_both p (no_both_of_two_gate_slots p hgh hb_g hb_h hb2)

/-- **Case-I premise: the output is `false` at `{b}`.**  Same hypotheses; the output (an OR of
`∧`-gate leaves) is `false` at the weight-`1` input `{b}`. -/
theorem partner_output_false {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) {b : Fin n}
    {g h : Fin gc} (hgh : g ≠ h) (hb2 : (slotOcc p b).card = 2)
    (hb_g : (⟨g,0⟩ : Fin gc × Fin 2) ∈ slotOcc p b ∨ (⟨g,1⟩ : Fin gc × Fin 2) ∈ slotOcc p b)
    (hb_h : (⟨h,0⟩ : Fin gc × Fin 2) ∈ slotOcc p b ∨ (⟨h,1⟩ : Fin gc × Fin 2) ∈ slotOcc p b) :
    pval p o (bIndicator ({b} : Finset (Fin n))) = false :=
  output_false_of_no_both p o hn hcomp (no_both_of_two_gate_slots p hgh hb_g hb_h hb2)

/-- **Direct-entry lemma for a `∧`-gate.**  If `y` is an implicant of an `∧`-gate `k` and `y` is NOT
an implicant of any smaller `∧`-gate (all smaller AND-gates false at `{y}`), then `y` occupies both
argument slots of `k`. -/
theorem both_of_min_implicant {p : Cslib.Circuits.Program signature n gc} {y : Fin n}
    {k : Fin gc} (hand : (p.lines k).op = GateOp.and)
    (htrue : Contains (pval p (Wire.gate k)) ({y} : Finset (Fin n)))
    (hmin : ∀ m : Fin gc, m.val < k.val → (p.lines m).op = GateOp.and →
      pval p (Wire.gate m) (bIndicator ({y} : Finset (Fin n))) = false) :
    slotHas p y (⟨k,0⟩ : Fin gc × Fin 2) ∧ slotHas p y (⟨k,1⟩ : Fin gc × Fin 2) := by
  have h0 : pval p (argW p k 0) (bIndicator ({y} : Finset (Fin n))) = true := by
    have h := htrue; rw [Contains, pval_gate_and p k hand, Bool.and_eq_true] at h; exact h.1
  have h1 : pval p (argW p k 1) (bIndicator ({y} : Finset (Fin n))) = true := by
    have h := htrue; rw [Contains, pval_gate_and p k hand, Bool.and_eq_true] at h; exact h.2
  have step : ∀ t : Fin 2, pval p (argW p k t) (bIndicator ({y} : Finset (Fin n))) = true →
      y ∈ ovars p (argW p k t) := by
    intro t ht
    obtain ⟨L, hL, hval⟩ := (expand p (argW p k t) _).mp ht
    rcases L with u | m
    · have hu : u ∈ ({y} : Finset (Fin n)) := by simpa [leafFun, bIndicator_apply] using hval
      rw [Finset.mem_singleton] at hu; rw [← hu]
      exact (mem_ovars p (argW p k t) u).mpr hL
    · exfalso
      have hlt : m.val < wIdx (argW p k t) := oleaves_inr_lt p (argW p k t) m hL
      have hle : wIdx (argW p k t) ≤ k.val := by
        fin_cases t
        · simpa [argW_zero] using wIdx_arg0_le p k
        · simpa [argW_one] using wIdx_arg1_le p k
      have handm : (p.lines m).op = GateOp.and := oleaves_inr_is_and p (argW p k t) m hL
      have := hmin m (by omega) handm
      have : leafFun p (Sum.inr m) (bIndicator ({y} : Finset (Fin n))) = false := this
      rw [this] at hval; exact absurd hval (by simp)
  exact ⟨⟨hand, step 0 h0⟩, ⟨hand, step 1 h1⟩⟩

/-! ### Closing  Case I: `PartnerCore3` is structurally impossible

The paper closes Case I (`b, c` partners of a both-arguments variable `x`, opposite in a common gate
`h ≠ g`) by a long prime-implicant descent (Cases I.1–I.3).  We give a direct, fully structural
argument, using only the weight-`1` / weight-`2` truth values of `T_n^2`:

* `wire_bad_descent`: a wire true at `{x,y}` but false at `{x}` either has `y ∈ ovars`, or contains a
  smaller `∧`-gate that is true at `{x,y}` and false at `{x}` ("bad");
* `exists_bad_and`: hence a `T_n^2` output (false at `{x}`, true at `{x,y}`, `y ∉ ovars o`) has a bad
  `∧`-gate;
* `min_bad_gate_is_h`: the *minimal* bad `∧`-gate must equal `h`, with its false-at-`{x}` argument
  being the `γ`-slot (the one carrying `y`);
* `bad_pair_result`: packages this with the minimality witness;
* `caseI_core`: applying it to `b` (argument `γ`) and to `c` (argument `1-γ`) makes both arguments of
  `h` false at `{x}`, yet `h` is true at `{x,b}`, forcing `b ∈ ovars (argW h (1-γ))` — impossible since
  `b`'s slots are `(g,k)`, `(h,γ)`;
* `partner_core3_disproved`: therefore `PartnerCore3 p` holds for every `T_n^2`-computing `p`.
-/

theorem wire_bad_descent (p : Cslib.Circuits.Program signature n gc) {x y : Fin n}
    (w : Wire n gc)
    (htrue : pval p w (bIndicator ({x, y} : Finset (Fin n))) = true)
    (hfalse : pval p w (bIndicator ({x} : Finset (Fin n))) = false) :
    y ∈ ovars p w ∨
      ∃ m : Fin gc, m.val < wIdx w ∧ (p.lines m).op = GateOp.and ∧
        pval p (Wire.gate m) (bIndicator ({x, y} : Finset (Fin n))) = true ∧
        pval p (Wire.gate m) (bIndicator ({x} : Finset (Fin n))) = false := by
  induction w using (measure wIdx).wf.induction with
  | _ w ih =>
    cases w with
    | input j =>
      left
      -- pval(input j) = x j; true at {x,y}: j ∈ {x,y}; false at {x}: j ∉ {x}
      have h1 : j ∈ ({x, y} : Finset (Fin n)) := by
        simpa [pval_input, bIndicator_apply] using htrue
      have h2 : j ∉ ({x} : Finset (Fin n)) := by
        simpa [pval_input, bIndicator_apply] using hfalse
      rw [Finset.mem_insert, Finset.mem_singleton] at h1
      rw [ovars_input, Finset.mem_singleton]
      rcases h1 with e | e
      · exact absurd (by rw [e]; exact Finset.mem_singleton_self x) h2
      · exact e.symm
    | gate g =>
      by_cases hor : isOrG (p.lines g).op = true
      · -- OR gate
        have hor' := (isOrG_iff _).mp hor
        have hf : pval p (arg0 p g) (bIndicator ({x} : Finset (Fin n))) = false ∧
                  pval p (arg1 p g) (bIndicator ({x} : Finset (Fin n))) = false := by
          have h := hfalse; rw [pval_gate_or p g hor', Bool.or_eq_false_iff] at h; exact h
        have ht : pval p (arg0 p g) (bIndicator ({x, y} : Finset (Fin n))) = true ∨
                  pval p (arg1 p g) (bIndicator ({x, y} : Finset (Fin n))) = true := by
          have h := htrue; rw [pval_gate_or p g hor', Bool.or_eq_true] at h; exact h
        rcases ht with h | h
        · have := ih (arg0 p g) (wIdx_arg0_lt p g) h hf.1
          rcases this with hv | ⟨m, hlt, hand, ht', hf'⟩
          · left; rw [ovars_gate_or p g hor']; exact Finset.mem_union_left _ hv
          · right; exact ⟨m, by have := wIdx_arg0_lt p g; omega, hand, ht', hf'⟩
        · have := ih (arg1 p g) (wIdx_arg1_lt p g) h hf.2
          rcases this with hv | ⟨m, hlt, hand, ht', hf'⟩
          · left; rw [ovars_gate_or p g hor']; exact Finset.mem_union_right _ hv
          · right; exact ⟨m, by have := wIdx_arg1_lt p g; omega, hand, ht', hf'⟩
      · -- AND gate: it is its own (leaf) witness
        right
        have hand := isOrG_false _ hor
        exact ⟨g, by simp [wIdx], hand, htrue, hfalse⟩

/-- **Bad-gate existence for the `{x,y}` vs `{x}` change**, when the output is `T_n^2`-like:
output `false` at `{x}`, `true` at `{x,y}`, and `y ∉ ovars o` (no input leaf).  Then there is an
AND-gate `m` true at `{x,y}` and false at `{x}`. -/
theorem exists_bad_and (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) {x y : Fin n}
    (hx : pval p o (bIndicator ({x} : Finset (Fin n))) = false)
    (hxy : pval p o (bIndicator ({x, y} : Finset (Fin n))) = true)
    (hyv : y ∉ ovars p o) :
    ∃ m : Fin gc, (p.lines m).op = GateOp.and ∧
      pval p (Wire.gate m) (bIndicator ({x, y} : Finset (Fin n))) = true ∧
      pval p (Wire.gate m) (bIndicator ({x} : Finset (Fin n))) = false := by
  -- first, get some bad AND gate via descent
  obtain hv | ⟨m, _, hand, ht, hf⟩ := wire_bad_descent p o hxy hx
  · exact absurd hv hyv
  · exact ⟨m, hand, ht, hf⟩

/-- An argument wire that is false at `{x}` but true at `{x,y}` must have `y` among its OR-leaf
variables (`y ∈ ovars`), *or* contain a smaller bad `∧`-gate (ruled out by minimality). -/
theorem arg_bad_descent (p : Cslib.Circuits.Program signature n gc) {x y : Fin n}
    (w : Wire n gc) (mw : ℕ) (hmw : wIdx w ≤ mw)
    (hmin : ∀ m' : Fin gc, m'.val < mw → (p.lines m').op = GateOp.and →
      pval p (Wire.gate m') (bIndicator ({x, y} : Finset (Fin n))) = false ∨
      pval p (Wire.gate m') (bIndicator ({x} : Finset (Fin n))) = true)
    (htrue : pval p w (bIndicator ({x, y} : Finset (Fin n))) = true)
    (hfalse : pval p w (bIndicator ({x} : Finset (Fin n))) = false) :
    y ∈ ovars p w := by
  obtain hv | ⟨m', hlt, hand, ht, hf⟩ := wire_bad_descent p w htrue hfalse
  · exact hv
  · exfalso
    have := hmin m' (by omega) hand
    rcases this with h | h
    · rw [h] at ht; exact absurd ht (by simp)
    · rw [h] at hf; exact absurd hf (by simp)

/-- "Bad at the `{x,y}` vs `{x}` change": an AND-gate true at `{x,y}` and false at `{x}`. -/
def BadAt (p : Cslib.Circuits.Program signature n gc) (x y : Fin n) (m : Fin gc) : Prop :=
  (p.lines m).op = GateOp.and ∧
    pval p (Wire.gate m) (bIndicator ({x, y} : Finset (Fin n))) = true ∧
    pval p (Wire.gate m) (bIndicator ({x} : Finset (Fin n))) = false

/-- **A wire false at `{x}` and true at `{x,y}` has some argument decomposition**: if it is an
AND-gate `m`, then at least one argument is false at `{x}`; and that argument is true at `{x,y}`. -/
theorem and_false_arg (p : Cslib.Circuits.Program signature n gc) {x y : Fin n} {m : Fin gc}
    (hand : (p.lines m).op = GateOp.and)
    (hfalse : pval p (Wire.gate m) (bIndicator ({x} : Finset (Fin n))) = false)
    (htrue : pval p (Wire.gate m) (bIndicator ({x, y} : Finset (Fin n))) = true) :
    ∃ t : Fin 2, pval p (argW p m t) (bIndicator ({x} : Finset (Fin n))) = false ∧
      pval p (argW p m t) (bIndicator ({x, y} : Finset (Fin n))) = true := by
  have h1 : pval p (argW p m 1) (bIndicator ({x} : Finset (Fin n))) = false ∨
            pval p (argW p m 0) (bIndicator ({x} : Finset (Fin n))) = false := by
    by_contra hc
    push_neg at hc
    rw [pval_gate_and p m hand] at hfalse
    rw [Bool.and_eq_false_iff] at hfalse
    exact hfalse.elim hc.2 hc.1
  have ht0 : pval p (argW p m 0) (bIndicator ({x, y} : Finset (Fin n))) = true := by
    have := htrue; rw [pval_gate_and p m hand, Bool.and_eq_true] at this; exact this.1
  have ht1 : pval p (argW p m 1) (bIndicator ({x, y} : Finset (Fin n))) = true := by
    have := htrue; rw [pval_gate_and p m hand, Bool.and_eq_true] at this; exact this.2
  rcases h1 with h | h
  · exact ⟨1, h, ht1⟩
  · exact ⟨0, h, ht0⟩

/-- A slot `(m,t)` containing `y` is one of `y`'s two slots `{(g,k),(h,γ)}`. -/
theorem slot_mem_of_ymem (p : Cslib.Circuits.Program signature n gc) {y : Fin n}
    {g h : Fin gc} {k γ : Fin 2}
    (hy : slotOcc p y = {(⟨g,k⟩ : Fin gc × Fin 2), ⟨h,γ⟩})
    {m : Fin gc} {t : Fin 2} (hand : (p.lines m).op = GateOp.and)
    (hym : y ∈ ovars p (argW p m t)) :
    (⟨m,t⟩ : Fin gc × Fin 2) = ⟨g,k⟩ ∨ (⟨m,t⟩ : Fin gc × Fin 2) = ⟨h,γ⟩ := by
  have hm : (⟨m,t⟩ : Fin gc × Fin 2) ∈ slotOcc p y := (mem_slotOcc p y _).mpr ⟨hand, hym⟩
  rw [hy, Finset.mem_insert, Finset.mem_singleton] at hm
  exact hm

/-- If `x ∉ ovars (argW m t)` and `x`'s slots are exactly `g`'s two args, then `(m,t)` is not an
argument slot of `g`. -/
theorem not_g_slot_of_xnot (p : Cslib.Circuits.Program signature n gc) {x : Fin n} {g : Fin gc}
    (hx : slotOcc p x = {(⟨g,0⟩ : Fin gc × Fin 2), ⟨g,1⟩})
    {m : Fin gc} {t : Fin 2} (hand : (p.lines m).op = GateOp.and)
    (hxnot : x ∉ ovars p (argW p m t)) :
    (⟨m,t⟩ : Fin gc × Fin 2) ≠ ⟨g,0⟩ ∧ (⟨m,t⟩ : Fin gc × Fin 2) ≠ ⟨g,1⟩ := by
  constructor
  · intro h
    apply hxnot
    have : (⟨m,t⟩ : Fin gc × Fin 2) ∈ slotOcc p x := by rw [hx, h]; exact Finset.mem_insert_self _ _
    exact ((mem_slotOcc p x _).mp this).2
  · intro h
    apply hxnot
    have : (⟨m,t⟩ : Fin gc × Fin 2) ∈ slotOcc p x := by
      rw [hx, h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact ((mem_slotOcc p x _).mp this).2

/-- **The minimal bad `∧`-gate for the `{x,y}`/`{x}` change equals `h`**, and its false-at-`{x}`
argument is the `γ`-slot, carrying `y`.

Here `y`'s slots are `{(g,k),(h,γ)}` with `h ≠ g`, and `x`'s slots are exactly `g`'s two arguments. -/
theorem min_bad_gate_is_h (p : Cslib.Circuits.Program signature n gc) {x y : Fin n}
    (g h : Fin gc) (k γ : Fin 2) (hgh : g ≠ h)
    (hx : slotOcc p x = {(⟨g,0⟩ : Fin gc × Fin 2), ⟨g,1⟩})
    (hy : slotOcc p y = {(⟨g,k⟩ : Fin gc × Fin 2), ⟨h,γ⟩})
    {m : Fin gc} (handm : (p.lines m).op = GateOp.and)
    (htrue : pval p (Wire.gate m) (bIndicator ({x, y} : Finset (Fin n))) = true)
    (hfalse : pval p (Wire.gate m) (bIndicator ({x} : Finset (Fin n))) = false)
    (hmin : ∀ m' : Fin gc, m'.val < m.val → (p.lines m').op = GateOp.and →
      pval p (Wire.gate m') (bIndicator ({x, y} : Finset (Fin n))) = false ∨
      pval p (Wire.gate m') (bIndicator ({x} : Finset (Fin n))) = true) :
    m = h ∧ pval p (argW p h γ) (bIndicator ({x} : Finset (Fin n))) = false ∧
      y ∈ ovars p (argW p h γ) := by
  obtain ⟨t, htf, htt⟩ := and_false_arg p handm hfalse htrue
  have hmw : wIdx (argW p m t) ≤ m.val := by
    fin_cases t
    · simpa [argW_zero] using wIdx_arg0_le p m
    · simpa [argW_one] using wIdx_arg1_le p m
  have hdes : y ∈ ovars p (argW p m t) :=
    arg_bad_descent p (argW p m t) m.val hmw (fun m' hlt handm' => hmin m' hlt handm') htt htf
  have hxnot : x ∉ ovars p (argW p m t) := by
    intro hxin
    have : pval p (argW p m t) (bIndicator ({x} : Finset (Fin n))) = true :=
      pval_true_of_mem p (argW p m t) x _ hxin (by simp [bIndicator_apply])
    rw [this] at htf; exact absurd htf (by simp)
  have hslot := slot_mem_of_ymem p hy handm hdes
  have hnotg := not_g_slot_of_xnot p hx handm hxnot
  rcases hslot with e | e
  · -- (m,t) = (g,k) ; but this is (g,0) or (g,1), contradicting hnotg
    exfalso
    -- e : (⟨m,t⟩) = ⟨g,k⟩. Then (⟨m,t⟩) = (g,0) or (g,1) depending on k, contradicting hnotg.
    rcases (show k = 0 ∨ k = 1 from by fin_cases k <;> simp) with hk | hk
    · apply hnotg.1; rw [e, hk]
    · apply hnotg.2; rw [e, hk]
  · have hm : m = h := congrArg Prod.fst e
    have ht : t = γ := congrArg Prod.snd e
    subst hm; subst ht
    exact ⟨rfl, htf, hdes⟩

/-- **Bad-pair result.**  For a `T_n^2` output `o` (`x` weight-1 ⇒ out false, `x,y` weight-2 ⇒ out
true; `x ∉ ovars o`), if `x` occupies both args of `g` and `y` has weight-2 slots
`{(g,k),(h,γ)}` with `h ≠ g`, then the minimal bad `∧`-gate is `h`, i.e. `h` is true at `{x,y}`, false
at `{x}`, the `γ`-argument is false at `{x}`, and `y ∈ ovars (argW h γ)`.

Here `hyp` isolates the T₂ input facts. -/
theorem bad_pair_result (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) {x y : Fin n}
    (hn : 2 ≤ n)
    (hxf : pval p o (bIndicator ({x} : Finset (Fin n))) = false)
    (hxyf : pval p o (bIndicator ({x, y} : Finset (Fin n))) = true)
    (hovx : x ∉ ovars p o) (hovy : y ∉ ovars p o)
    (g h : Fin gc) (k γ : Fin 2) (hgh : g ≠ h)
    (hx : slotOcc p x = {(⟨g,0⟩ : Fin gc × Fin 2), ⟨g,1⟩})
    (hy : slotOcc p y = {(⟨g,k⟩ : Fin gc × Fin 2), ⟨h,γ⟩})
    (hand : (p.lines h).op = GateOp.and) :
    pval p (Wire.gate h) (bIndicator ({x, y} : Finset (Fin n))) = true ∧
    pval p (Wire.gate h) (bIndicator ({x} : Finset (Fin n))) = false ∧
    pval p (argW p h γ) (bIndicator ({x} : Finset (Fin n))) = false ∧
    y ∈ ovars p (argW p h γ) ∧
    (∀ m' : Fin gc, m'.val < h.val → (p.lines m').op = GateOp.and →
      pval p (Wire.gate m') (bIndicator ({x, y} : Finset (Fin n))) = false ∨
      pval p (Wire.gate m') (bIndicator ({x} : Finset (Fin n))) = true) := by
  classical
  -- existence of a bad AND gate
  obtain ⟨m0, hand0, ht0, hf0⟩ := exists_bad_and p o hxf hxyf hovy
  -- minimal bad AND gate by index
  set S : Finset (Fin gc) := Finset.univ.filter (fun m => (p.lines m).op = GateOp.and ∧
    pval p (Wire.gate m) (bIndicator ({x, y} : Finset (Fin n))) = true ∧
    pval p (Wire.gate m) (bIndicator ({x} : Finset (Fin n))) = false) with hS
  have hne : S.Nonempty := ⟨m0, by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hand0, ht0, hf0⟩⟩
  obtain ⟨m, hmS, hmmin⟩ := Finset.exists_min_image S (fun j => j.val) hne
  rw [hS, Finset.mem_filter] at hmS
  obtain ⟨_, handm, htm, hfm⟩ := hmS
  have hmin : ∀ m' : Fin gc, m'.val < m.val → (p.lines m').op = GateOp.and →
      pval p (Wire.gate m') (bIndicator ({x, y} : Finset (Fin n))) = false ∨
      pval p (Wire.gate m') (bIndicator ({x} : Finset (Fin n))) = true := by
    intro m' hlt hand'
    by_contra hc
    push Not at hc
    obtain ⟨ht', hf'⟩ := hc
    have ht'T : pval p (Wire.gate m') (bIndicator ({x, y} : Finset (Fin n))) = true := by
      cases hv : pval p (Wire.gate m') (bIndicator ({x, y} : Finset (Fin n))) <;> simp_all
    have hf'F : pval p (Wire.gate m') (bIndicator ({x} : Finset (Fin n))) = false := by
      cases hv : pval p (Wire.gate m') (bIndicator ({x} : Finset (Fin n))) <;> simp_all
    have hmem : m' ∈ S := by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hand', ht'T, hf'F⟩
    have := hmmin m' hmem
    omega
  obtain ⟨hmh, hγf, hyγ⟩ := min_bad_gate_is_h p g h k γ hgh hx hy handm htm hfm hmin
  subst hmh
  exact ⟨htm, hfm, hγf, hyγ, hmin⟩

/-- **Case-I core, slot-structural form.** -/
theorem caseI_core (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc) {x b c : Fin n}
    (hn : 2 ≤ n) (hcomp : ∀ z, pval p o z = threshold n 2 z)
    (g h : Fin gc) (k γ : Fin 2) (hgh : g ≠ h) (hand : (p.lines h).op = GateOp.and)
    (hx : slotOcc p x = {(⟨g,0⟩ : Fin gc × Fin 2), ⟨g,1⟩})
    (hb : slotOcc p b = {(⟨g,k⟩ : Fin gc × Fin 2), ⟨h,γ⟩})
    (hc : slotOcc p c = {(⟨g,k⟩ : Fin gc × Fin 2), ⟨h,1 - γ⟩})
    (hxb : x ≠ b) (hxc : x ≠ c) : False := by
  classical
  have hov : ovars p o = ∅ := ovars_output_empty p o hn hcomp
  have hxf : pval p o (bIndicator ({x} : Finset (Fin n))) = false := by
    rw [hcomp]; exact threshold_two_one hn x
  have hxbf : pval p o (bIndicator ({x, b} : Finset (Fin n))) = true := by
    rw [hcomp]; exact threshold_two_two x b hxb
  have hxcf : pval p o (bIndicator ({x, c} : Finset (Fin n))) = true := by
    rw [hcomp]; exact threshold_two_two x c hxc
  have hovx : x ∉ ovars p o := by rw [hov]; exact Finset.notMem_empty _
  have hovb : b ∉ ovars p o := by rw [hov]; exact Finset.notMem_empty _
  have hovc : c ∉ ovars p o := by rw [hov]; exact Finset.notMem_empty _
  obtain ⟨hhtrue, -, hγf, hbγ, hminb⟩ :=
    bad_pair_result p o hn hxf hxbf hovx hovb g h k γ hgh hx hb hand
  -- argW h (1-γ) true at {x,b}
  have h1 : pval p (argW p h (1 - γ)) (bIndicator ({x, b} : Finset (Fin n))) = true := by
    have := hhtrue; rw [pval_gate_and p h hand, Bool.and_eq_true] at this
    have harg : ∀ t : Fin 2, pval p (argW p h t) (bIndicator ({x, b} : Finset (Fin n))) = true := by
      intro t; fin_cases t
      · simpa using this.1
      · simpa using this.2
    exact harg (1 - γ)
  -- argW h (1-γ) false at {x}: from c-side (c opposite). Actually we need it. Get via min_bad on c OR arg_bad.
  -- argW h (1-γ) false@{x}: prove via arg_bad_descent using hminb.
  have ht1 : pval p (argW p h (1 - γ)) (bIndicator ({x} : Finset (Fin n))) = false := by
    -- from c side: bad pair for c has false arg (1-γ)
    have hxcf' := hxcf
    obtain ⟨-, -, hγcf, -, -⟩ :=
      bad_pair_result p o hn hxf hxcf' hovx hovc g h k (1 - γ) hgh hx hc hand
    exact hγcf
  have hmw : wIdx (argW p h (1 - γ)) ≤ h.val := by
    have : ∀ t : Fin 2, wIdx (argW p h t) ≤ h.val := by
      intro t; fin_cases t
      · simpa [argW_zero] using wIdx_arg0_le p h
      · simpa [argW_one] using wIdx_arg1_le p h
    exact this (1 - γ)
  have hb1 : b ∈ ovars p (argW p h (1 - γ)) :=
    arg_bad_descent p (argW p h (1 - γ)) h.val hmw hminb h1 ht1
  have hmem : (⟨h,1-γ⟩ : Fin gc × Fin 2) ∈ slotOcc p b := (mem_slotOcc p b _).mpr ⟨hand, hb1⟩
  rw [hb, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with e | e
  · -- e : (h,1-γ) = (g,k); but then h = g
    simp only [Prod.mk.injEq] at e
    exact absurd e.1 hgh.symm
  · -- e : (h,1-γ) = (h,γ); then 1-γ = γ
    simp only [Prod.mk.injEq] at e
    exact one_sub_self_fin2 γ e.2.symm

/-- Slot pair extraction: two distinct-gate membership slots of a weight-2 variable are its slots. -/
theorem slotOcc_eq_of_two {y : Fin n} (p : Cslib.Circuits.Program signature n gc)
    {gk hγ : Fin gc × Fin 2} (hne : gk ≠ hγ)
    (h2 : (slotOcc p y).card = 2)
    (h1 : gk ∈ slotOcc p y) (h2mem : hγ ∈ slotOcc p y) :
    slotOcc p y = {gk, hγ} := by
  have hsub : ({gk, hγ} : Finset (Fin gc × Fin 2)) ⊆ slotOcc p y := by
    intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl; exacts [h1, h2mem]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, h2])).symm ▸ rfl

/-- **Case I is impossible.**  This discharges the residual `PartnerCore3`. -/
theorem partner_core3_disproved (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) :
    PartnerCore3 p := by
  intro g x b c hand hxb hxc hbc hx0 hx1 hx2 hb2 hc2 k hbk hck hopp
  classical
  have hxocc : slotOcc p x = {(⟨g,0⟩ : Fin gc × Fin 2), ⟨g,1⟩} := slotOcc_both_eq p g hand hx0 hx1 hx2
  obtain ⟨h, hgh, handh, hbopp⟩ := hopp
  -- b's slots: (g,k) [shared] and (h,β) [opposite]. c's: (g,k) and (h,1-β).
  rcases hbopp with ⟨hb0, hc1⟩ | ⟨hb1, hc0⟩
  · -- b ∈ (h,0), c ∈ (h,1)
    have hbgk : (⟨g,k⟩ : Fin gc × Fin 2) ∈ slotOcc p b := (mem_slotOcc p b _).mpr ⟨hand, hbk⟩
    have hbh0 : (⟨h,0⟩ : Fin gc × Fin 2) ∈ slotOcc p b := (mem_slotOcc p b _).mpr ⟨handh, hb0⟩
    have hne : (⟨g,k⟩ : Fin gc × Fin 2) ≠ ⟨h,0⟩ := by
      intro e; exact hgh (Prod.ext_iff.mp e).1.symm
    have hbocc : slotOcc p b = {(⟨g,k⟩ : Fin gc × Fin 2), ⟨h,0⟩} := slotOcc_eq_of_two p hne hb2 hbgk hbh0
    have hcgk : (⟨g,k⟩ : Fin gc × Fin 2) ∈ slotOcc p c := (mem_slotOcc p c _).mpr ⟨hand, hck⟩
    have hch1 : (⟨h,1⟩ : Fin gc × Fin 2) ∈ slotOcc p c := (mem_slotOcc p c _).mpr ⟨handh, hc1⟩
    have hne2 : (⟨g,k⟩ : Fin gc × Fin 2) ≠ ⟨h,1⟩ := by
      intro e; exact hgh (Prod.ext_iff.mp e).1.symm
    have hcocc : slotOcc p c = {(⟨g,k⟩ : Fin gc × Fin 2), ⟨h,1⟩} := slotOcc_eq_of_two p hne2 hc2 hcgk hch1
    -- apply caseI_core with γ = 0
    exact caseI_core p o hn hcomp g h k 0 hgh.symm handh hxocc hbocc (by simpa using hcocc) hxb hxc
  · -- b ∈ (h,1), c ∈ (h,0)
    have hbgk : (⟨g,k⟩ : Fin gc × Fin 2) ∈ slotOcc p b := (mem_slotOcc p b _).mpr ⟨hand, hbk⟩
    have hbh1 : (⟨h,1⟩ : Fin gc × Fin 2) ∈ slotOcc p b := (mem_slotOcc p b _).mpr ⟨handh, hb1⟩
    have hne : (⟨g,k⟩ : Fin gc × Fin 2) ≠ ⟨h,1⟩ := by
      intro e; exact hgh (Prod.ext_iff.mp e).1.symm
    have hbocc : slotOcc p b = {(⟨g,k⟩ : Fin gc × Fin 2), ⟨h,1⟩} := slotOcc_eq_of_two p hne hb2 hbgk hbh1
    have hcgk : (⟨g,k⟩ : Fin gc × Fin 2) ∈ slotOcc p c := (mem_slotOcc p c _).mpr ⟨hand, hck⟩
    have hch0 : (⟨h,0⟩ : Fin gc × Fin 2) ∈ slotOcc p c := (mem_slotOcc p c _).mpr ⟨handh, hc0⟩
    have hne2 : (⟨g,k⟩ : Fin gc × Fin 2) ≠ ⟨h,0⟩ := by
      intro e; exact hgh (Prod.ext_iff.mp e).1.symm
    have hcocc : slotOcc p c = {(⟨g,k⟩ : Fin gc × Fin 2), ⟨h,0⟩} := slotOcc_eq_of_two p hne2 hc2 hcgk hch0
    -- apply caseI_core with γ = 1: b slots {(g,k),(h,1)}, c slots {(g,k),(h,1-1)=(h,0)}
    exact caseI_core p o hn hcomp g h k 1 hgh.symm handh hxocc hbocc (by simpa using hcocc) hxb hxc


/-- **Paragraph (v), `p ≤ 2L − q`, unconditionally.**  The counting core `slotMat_p_le` combined with
the structural Case-I engine `partner_core3_disproved` (discharging the sole remaining prime-implicant
residual) yields the paper's bound on `Aᵀ = slotMat` with no residual hypothesis. -/
theorem slotMat_p_le_uncond {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (h2 : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) :
    (ThreshMon.Lin.Circuit.Counting.weight2Rows (slotMat p)).card
      ≤ 2 * andCard p - (ThreshMon.Lin.Circuit.lightRows (slotMat p)).card :=
  slotMat_p_le_of_partner2 p o h2 hcomp
    (partner2_of_partner3 p o h2 hcomp (partner_core3_disproved p o h2 hcomp))


/-- **Paragraph (v): no `∧`-argument slot carries three weight-2 variables (unconditional).**
This is the paper's structural `hno3` statement, now fully discharged by the Case-I engine. -/
theorem no_three_share_slot_uncond {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (h2 : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) :
    ∀ (sl : Fin (gc*2)) (a b c : Fin n), a ≠ b → a ≠ c → b ≠ c →
      (slotOcc p a).card = 2 → (slotOcc p b).card = 2 → (slotOcc p c).card = 2 →
      ¬ (slotHas p a ((finProdFinEquiv (m := gc) (n := 2)).symm sl) ∧
         slotHas p b ((finProdFinEquiv (m := gc) (n := 2)).symm sl) ∧
         slotHas p c ((finProdFinEquiv (m := gc) (n := 2)).symm sl)) :=
  no_three_share_of_partner2 p o h2 hcomp
    (partner2_of_partner3 p o h2 hcomp (partner_core3_disproved p o h2 hcomp))


/-! ### Paragraph (v): the family parameter `r` (`σ ∨ e₁, …, σ ∨ e_r`)

The paper bounds the largest number `r` of rows of `Aᵀ = slotMat` of the form `σ ∨ e₁, …, σ ∨ e_r`
(`e_i` a weight-`1` row, `σ` a fixed row), concluding `r ≤ L`, and `r ≤ 2` when `|σ| = 1`.  A row of
`Aᵀ` indexed by variable `j` is the support `slotOcc p j`; a row `σ ∨ e` is thus a variable whose slot
set is `σ ∪ {s}` for a single extra slot `s ∉ σ`.  `famMembers` is the set of such variables. -/

/-- The `σ`-family of `Aᵀ = slotMat`: variables `j` whose `∧`-slot set is `σ` together with exactly
one further slot `s ∉ σ`.  These are the paper's rows `σ ∨ e` sharing the common part `σ`. -/
noncomputable def famMembers {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (σ : Finset (Fin gc × Fin 2)) : Finset (Fin n) :=
  Finset.univ.filter (fun j => ∃ s, s ∉ σ ∧ slotOcc p j = insert s σ)

@[simp] theorem mem_famMembers {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (σ : Finset (Fin gc × Fin 2)) (j : Fin n) :
    j ∈ famMembers p σ ↔ ∃ s, s ∉ σ ∧ slotOcc p j = insert s σ := by
  classical
  simp [famMembers]

/-- **`|σ| = 1` implies the family has at most two members** (the paper's `r ≤ 2` for `|σ| = 1`).
With `σ = {s0}` the family is exactly the set of weight-`2` variables occupying the slot `s0`; three
of them would be three weight-`2` variables sharing an `∧`-argument slot, excluded by
`no_three_share_slot_uncond`. -/
theorem famMembers_card_le_two_of_singleton {n gc : ℕ}
    (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (h2 : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    (s0 : Fin gc × Fin 2) :
    (famMembers p ({s0} : Finset (Fin gc × Fin 2))).card ≤ 2 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := exists_three_distinct _ hcon
  rw [mem_famMembers] at ha hb hc
  obtain ⟨sa, hsa, hja⟩ := ha
  obtain ⟨sb, hsb, hjb⟩ := hb
  obtain ⟨sc, hsc, hjc⟩ := hc
  have hca : (slotOcc p a).card = 2 := by
    rw [hja, Finset.card_insert_of_notMem hsa, Finset.card_singleton]
  have hcb : (slotOcc p b).card = 2 := by
    rw [hjb, Finset.card_insert_of_notMem hsb, Finset.card_singleton]
  have hcc : (slotOcc p c).card = 2 := by
    rw [hjc, Finset.card_insert_of_notMem hsc, Finset.card_singleton]
  have hmem0 : ∀ j (s : Fin gc × Fin 2), slotOcc p j = insert s ({s0}) → slotHas p j s0 := by
    intro j s hj
    have : s0 ∈ slotOcc p j := by
      rw [hj]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (mem_slotOcc p j s0).mp this
  have hsa0 : slotHas p a s0 := hmem0 a sa hja
  have hsb0 : slotHas p b s0 := hmem0 b sb hjb
  have hsc0 : slotHas p c s0 := hmem0 c sc hjc
  set sl : Fin (gc*2) := finProdFinEquiv (m := gc) (n := 2) s0 with hsl
  have hs0eq : (finProdFinEquiv (m := gc) (n := 2)).symm sl = s0 := by
    rw [hsl, Equiv.symm_apply_apply]
  exact no_three_share_slot_uncond p o h2 hcomp sl a b c hab hac hbc hca hcb hcc
    ⟨by rwa [hs0eq], by rwa [hs0eq], by rwa [hs0eq]⟩

/-- For a family member `j ∈ famMembers p σ`, its **extra slot** `s ∉ σ` with
`slotOcc p j = insert s σ` (unique, since `famMembers` requires it). -/
noncomputable def famExtra {n gc : ℕ} {p : Cslib.Circuits.Program signature n gc}
    {σ : Finset (Fin gc × Fin 2)} {j : Fin n} (hj : j ∈ famMembers p σ) : Fin gc × Fin 2 :=
  Classical.choose ((mem_famMembers p σ j).mp hj)

theorem famExtra_spec {n gc : ℕ} {p : Cslib.Circuits.Program signature n gc}
    {σ : Finset (Fin gc × Fin 2)} {j : Fin n} (hj : j ∈ famMembers p σ) :
    famExtra hj ∉ σ ∧ slotOcc p j = insert (famExtra hj) σ :=
  Classical.choose_spec ((mem_famMembers p σ j).mp hj)

theorem famExtra_mem_slotOcc {n gc : ℕ} {p : Cslib.Circuits.Program signature n gc}
    {σ : Finset (Fin gc × Fin 2)} {j : Fin n} (hj : j ∈ famMembers p σ) :
    famExtra hj ∈ slotOcc p j := by
  obtain ⟨-, hsj⟩ := famExtra_spec hj
  rw [hsj]; exact Finset.mem_insert_self _ _

/-- The extra slot of a family member lies in an `∧`-gate. -/
theorem famExtra_gate_and {n gc : ℕ} {p : Cslib.Circuits.Program signature n gc}
    {σ : Finset (Fin gc × Fin 2)} {j : Fin n} (hj : j ∈ famMembers p σ) :
    (p.lines (famExtra hj).1).op = GateOp.and :=
  ((mem_slotOcc p j (famExtra hj)).mp (famExtra_mem_slotOcc hj)).1

/-- **Case II of paragraph (v): distinct-gate extras give `r ≤ L`.**  If the extra slots of a family
lie in pairwise-distinct `∧`-gates, then the number of family members is at most the number of
`∧`-gates `L`. -/
theorem andGateSet_mem_of_and {n gc : ℕ} {p : Cslib.Circuits.Program signature n gc}
    {m : Fin gc} (hm : (p.lines m).op = GateOp.and) :
    m ∈ ThreshMon.Lin.Circuit.Counting.andGateSet p := by
  classical
  unfold ThreshMon.Lin.Circuit.Counting.andGateSet
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hm⟩

theorem famMembers_card_le_andCard_of_distinct_gates {n gc : ℕ}
    {p : Cslib.Circuits.Program signature n gc} {σ : Finset (Fin gc × Fin 2)}
    (hgate : ∀ (a b : Fin n) (ha : a ∈ famMembers p σ) (hb : b ∈ famMembers p σ),
      a ≠ b → (famExtra ha).1 ≠ (famExtra hb).1) :
    (famMembers p σ).card ≤ Extract.andCard p := by
  classical
  set F := famMembers p σ with hF
  have hinj : Set.InjOn (fun (j : {x // x ∈ F}) => (famExtra j.2).1) (↑F.attach) := by
    intro a _ b _ heq
    have ha' : a.1 ∈ famMembers p σ := a.2
    have hb' : b.1 ∈ famMembers p σ := b.2
    by_contra hne
    have hab : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    exact hgate a.1 b.1 ha' hb' hab heq
  have hle := Finset.card_le_card_of_injOn (fun (j : {x // x ∈ F}) => (famExtra j.2).1)
    (fun j _ => andGateSet_mem_of_and (famExtra_gate_and j.2)) hinj
  rw [Finset.card_attach] at hle
  rwa [ThreshMon.Lin.Circuit.Counting.andGateSet_card] at hle

/-- If `w` is in `argW k u` and also occupies the sibling slot `(k, 1−u)`, then `w` is in **both**
arguments of `k`. -/
theorem both_args_of_slot {n gc : ℕ} {p : Cslib.Circuits.Program signature n gc} {k : Fin gc}
    {w : Fin n} {u : Fin 2} (h1 : w ∈ ovars p (argW p k u))
    (h2 : w ∈ ovars p (argW p k (1 - u))) :
    w ∈ ovars p (argW p k 0) ∧ w ∈ ovars p (argW p k 1) := by
  have key : ∀ v : Fin 2, v = u ∨ v = 1 - u := by
    intro v; fin_cases u <;> fin_cases v <;> simp
  constructor
  · rcases key 0 with h | h <;> rw [h] <;> assumption
  · rcases key 1 with h | h <;> rw [h] <;> assumption

/-- **Lemma B: a live separating gate uses both extras.**  Let `x, y` be family members (`|σ|`
arbitrary).  If a **live** `∧`-gate `k` (an OR-leaf of the output) has `x` in its `t`-th argument and
`y` in its `(1−t)`-th, then `(k,t)` is `x`'s extra slot and `(k,1−t)` is `y`'s extra slot.

Otherwise one of `x, y` sits in **both** arguments of `k`, so `k` is true at a singleton `{x}` or
`{y}`, contradicting `k` being a live `T_n^2` OR-leaf (`both_args_gate_not_orleaf`). -/
theorem live_sep_both_extra {n gc : ℕ} {p : Cslib.Circuits.Program signature n gc} (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {σ : Finset (Fin gc × Fin 2)} {x y : Fin n}
    (hx : x ∈ famMembers p σ) (hy : y ∈ famMembers p σ)
    {k : Fin gc} (hand : (p.lines k).op = GateOp.and)
    (hlive : Sum.inr k ∈ oleaves p o)
    {t : Fin 2} (hxt : x ∈ ovars p (argW p k t)) (hyt : y ∈ ovars p (argW p k (1 - t))) :
    (⟨k, t⟩ : Fin gc × Fin 2) = famExtra hx ∧ (⟨k, 1 - t⟩ : Fin gc × Fin 2) = famExtra hy := by
  classical
  obtain ⟨-, hpx⟩ := famExtra_spec hx
  obtain ⟨-, hpy⟩ := famExtra_spec hy
  have hsig_x : σ ⊆ slotOcc p x := by rw [hpx]; exact Finset.subset_insert _ _
  have hsig_y : σ ⊆ slotOcc p y := by rw [hpy]; exact Finset.subset_insert _ _
  have no_both : ∀ w : Fin n, ¬ (w ∈ ovars p (argW p k 0) ∧ w ∈ ovars p (argW p k 1)) := by
    intro w ⟨h0, h1⟩
    exact both_args_gate_not_orleaf p o hn hcomp k hand h0 h1 hlive
  have arg_of_slot : ∀ (w : Fin n) (u : Fin 2),
      (⟨k, u⟩ : Fin gc × Fin 2) ∈ slotOcc p w → w ∈ ovars p (argW p k u) :=
    fun w u h => ((mem_slotOcc p w _).mp h).2
  have hxt_slot : (⟨k, t⟩ : Fin gc × Fin 2) ∈ slotOcc p x := (mem_slotOcc p x _).mpr ⟨hand, hxt⟩
  have hyt_slot : (⟨k, 1 - t⟩ : Fin gc × Fin 2) ∈ slotOcc p y := (mem_slotOcc p y _).mpr ⟨hand, hyt⟩
  rw [hpx] at hxt_slot; rw [hpy] at hyt_slot
  have hxt_or : (⟨k, t⟩ : Fin gc × Fin 2) = famExtra hx ∨ (⟨k, t⟩ : Fin gc × Fin 2) ∈ σ :=
    Finset.mem_insert.mp hxt_slot
  have hyt_or : (⟨k, 1 - t⟩ : Fin gc × Fin 2) = famExtra hy ∨ (⟨k, 1 - t⟩ : Fin gc × Fin 2) ∈ σ :=
    Finset.mem_insert.mp hyt_slot
  have hconj1 : (⟨k, t⟩ : Fin gc × Fin 2) = famExtra hx := by
    rcases hxt_or with h | h
    · exact h
    · exfalso
      rcases hyt_or with h' | h'
      · have hy2 : y ∈ ovars p (argW p k t) := arg_of_slot y t (hsig_y h)
        exact no_both y (both_args_of_slot hy2 hyt)
      · have hx2 : x ∈ ovars p (argW p k (1 - t)) := arg_of_slot x (1-t) (hsig_x h')
        exact no_both x (both_args_of_slot hxt hx2)
  have hconj2 : (⟨k, 1 - t⟩ : Fin gc × Fin 2) = famExtra hy := by
    rcases hyt_or with h | h
    · exact h
    · exfalso
      rcases hxt_or with h' | h'
      · have hx2 : x ∈ ovars p (argW p k (1 - t)) := arg_of_slot x (1 - t) (hsig_x h)
        exact no_both x (both_args_of_slot hxt hx2)
      · have hy2 : y ∈ ovars p (argW p k t) := arg_of_slot y t (hsig_y h')
        exact no_both y (both_args_of_slot hy2 hyt)
  exact ⟨hconj1, hconj2⟩

/-- Two distinct family members have distinct extra slots: if equal, their `slotOcc` coincide and
`twins_impossible` applies. -/
theorem famExtra_ne {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (h2 : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {σ : Finset (Fin gc × Fin 2)} {a b : Fin n}
    (ha : a ∈ famMembers p σ) (hb : b ∈ famMembers p σ) (hab : a ≠ b) :
    famExtra ha ≠ famExtra hb := by
  intro heq
  obtain ⟨-, hsa⟩ := famExtra_spec ha
  obtain ⟨-, hsb⟩ := famExtra_spec hb
  exact twins_impossible p o h2 hcomp hab (by rw [hsa, hsb, heq])




/-- **At most two family members share any single extra-gate.**  Family members' extra slots are
distinct (`famExtra_ne`), and a single `∧`-gate has only the two argument slots `(g,0)`, `(g,1)`; so at
most two members can have their extra in a fixed gate `g`. -/
theorem famMembers_per_gate_le_two {p : Cslib.Circuits.Program signature n gc} (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {σ : Finset (Fin gc × Fin 2)} {g : Fin gc} :
    ((famMembers p σ).filter (fun j =>
      ∀ hj : j ∈ famMembers p σ, (famExtra hj).1 = g)).card ≤ 2 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := exists_three_distinct _ hcon
  -- ha : a ∈ filter, so a ∈ famMembers and its extra gate = g
  rw [Finset.mem_filter] at ha hb hc
  obtain ⟨haM, haG⟩ := ha
  obtain ⟨hbM, hbG⟩ := hb
  obtain ⟨hcM, hcG⟩ := hc
  have ea : (famExtra haM).1 = g := haG haM
  have eb : (famExtra hbM).1 = g := hbG hbM
  have ec : (famExtra hcM).1 = g := hcG hcM
  -- extras all have gate g, distinct, but only 2 slots (g,0),(g,1)
  have hne_ab : famExtra haM ≠ famExtra hbM := famExtra_ne p o hn hcomp haM hbM hab
  have hne_ac : famExtra haM ≠ famExtra hcM := famExtra_ne p o hn hcomp haM hcM hac
  have hne_bc : famExtra hbM ≠ famExtra hcM := famExtra_ne p o hn hcomp hbM hcM hbc
  -- each extra is (g, arg); arg ∈ {0,1}; three distinct values in Fin 2 impossible
  have key : ∀ (x y : Fin n) (hx : x ∈ famMembers p σ) (hy : y ∈ famMembers p σ),
      (famExtra hx).1 = g → (famExtra hy).1 = g → x ≠ y → (famExtra hx).2 ≠ (famExtra hy).2 := by
    intro x y hx hy gx gy hxy harg
    apply famExtra_ne p o hn hcomp hx hy hxy
    rw [Prod.ext_iff]; exact ⟨gx.trans gy.symm, harg⟩
  have fin2_cases : ∀ u : Fin 2, u = 0 ∨ u = 1 := by intro u; fin_cases u <;> simp
  -- three args in {0,1} => two equal
  have argsF : (famExtra haM).2 = 0 ∨ (famExtra haM).2 = 1 := fin2_cases _
  have argsG : (famExtra hbM).2 = 0 ∨ (famExtra hbM).2 = 1 := fin2_cases _
  have argsH : (famExtra hcM).2 = 0 ∨ (famExtra hcM).2 = 1 := fin2_cases _
  rcases argsF with a0 | a1
  · rcases argsG with b0 | b1
    · exact hne_ab (by rw [Prod.ext_iff]; exact ⟨ea.trans eb.symm, by rw [a0, b0]⟩)
    · rcases argsH with c0 | c1
      · exact hne_ac (by rw [Prod.ext_iff]; exact ⟨ea.trans ec.symm, by rw [a0, c0]⟩)
      · exact hne_bc (by rw [Prod.ext_iff]; exact ⟨eb.trans ec.symm, by rw [b1, c1]⟩)
  · rcases argsG with b0 | b1
    · rcases argsH with c0 | c1
      · exact hne_bc (by rw [Prod.ext_iff]; exact ⟨eb.trans ec.symm, by rw [b0, c0]⟩)
      · exact hne_ac (by rw [Prod.ext_iff]; exact ⟨ea.trans ec.symm, by rw [a1, c1]⟩)
    · exact hne_ab (by rw [Prod.ext_iff]; exact ⟨ea.trans eb.symm, by rw [a1, b1]⟩)

/-- **Case-I slot contradiction (paragraph v, Case I).**  Three distinct family members `a,b,c`
(`|σ| ≥ 2`), with the extras of `a,b` opposite in a common gate `g = (g, α)`, `(g, 1−α)`, and with `a,c`
slot-opposite in a **live** `∧`-gate `k` (their occupied slots `(k,t)`, `(k,1−t)` each lie in `σ` or the
respective extra), are impossible.  The four placements collapse to `c = b`, a `σ`/extra clash, or `c`
sitting in both arguments of the live gate `k` — all contradictions. -/
theorem caseI_slot_contra {p : Cslib.Circuits.Program signature n gc} (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {σ : Finset (Fin gc × Fin 2)} (hσ2 : 2 ≤ σ.card)
    {a b c : Fin n} (ha : a ∈ famMembers p σ) (hb : b ∈ famMembers p σ) (hc : c ∈ famMembers p σ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {g : Fin gc} {α : Fin 2} (hpa : famExtra ha = (⟨g, α⟩ : Fin gc × Fin 2))
    (hpb : famExtra hb = (⟨g, 1 - α⟩ : Fin gc × Fin 2))
    {k : Fin gc} (hand : (p.lines k).op = GateOp.and) (hlive : Sum.inr k ∈ oleaves p o)
    {t : Fin 2}
    (hakt : (⟨k, t⟩ : Fin gc × Fin 2) = famExtra ha ∨ (⟨k, t⟩ : Fin gc × Fin 2) ∈ σ)
    (hckt : (⟨k, 1 - t⟩ : Fin gc × Fin 2) = famExtra hc ∨ (⟨k, 1 - t⟩ : Fin gc × Fin 2) ∈ σ) :
    False := by
  classical
  obtain ⟨-, hpa'⟩ := famExtra_spec ha
  obtain ⟨-, hpb'⟩ := famExtra_spec hb
  obtain ⟨-, hpc'⟩ := famExtra_spec hc
  have hpc_ne_pb : famExtra hb ≠ famExtra hc := famExtra_ne p o hn hcomp hb hc hbc
  have hsig_c : σ ⊆ slotOcc p c := by rw [hpc']; exact Finset.subset_insert _ _
  have hc_false : ∀ w : Fin n, ¬ (w ∈ ovars p (argW p k 0) ∧ w ∈ ovars p (argW p k 1)) := by
    intro w ⟨h0, h1⟩
    exact both_args_gate_not_orleaf p o hn hcomp k hand h0 h1 hlive
  have arg_of_slot : ∀ (w : Fin n) (u : Fin 2), (⟨k,u⟩ : Fin gc × Fin 2) ∈ slotOcc p w →
      w ∈ ovars p (argW p k u) := fun w u h => ((mem_slotOcc p w _).mp h).2
  rcases hakt with hkt_a | hkt_s <;> rcases hckt with hckt_c | hckt_s
  · -- (k,t)=pa, (k,1-t)=pc
    exfalso
    -- k=g, t=α ; pc = (k,1-t) = (g,1-α) = pb
    have hkt : (⟨k, t⟩ : Fin gc × Fin 2) = (⟨g, α⟩ : Fin gc × Fin 2) := hkt_a.trans hpa
    have hk : k = g := congrArg Prod.fst hkt
    have ht : t = α := congrArg Prod.snd hkt
    have : famExtra hb = famExtra hc := by
      rw [hpb, ← hckt_c]
      rw [hk, show (1 : Fin 2) - t = 1 - α from by rw [ht]]
    exact hpc_ne_pb this
  · -- (k,t)=pa, (k,1-t)∈σ, but equals pb ∈ not σ
    exfalso
    have hkt : (⟨k, t⟩ : Fin gc × Fin 2) = (⟨g, α⟩ : Fin gc × Fin 2) := hkt_a.trans hpa
    have hk : k = g := congrArg Prod.fst hkt
    have ht : t = α := congrArg Prod.snd hkt
    have heq : (⟨k, 1 - t⟩ : Fin gc × Fin 2) = (⟨g, 1 - α⟩ : Fin gc × Fin 2) := by
      rw [hk, show (1 : Fin 2) - t = 1 - α from by rw [ht]]
    rw [heq, ← hpb] at hckt_s
    exact (famExtra_spec hb).1 hckt_s
  · -- (k,t)∈σ, (k,1-t)=pc : c in both args
    exfalso
    have hck_t : c ∈ ovars p (argW p k t) := arg_of_slot c t (hsig_c hkt_s)
    have hck_1t : c ∈ ovars p (argW p k (1 - t)) :=
      arg_of_slot c (1-t) (by rw [hckt_c]; exact famExtra_mem_slotOcc hc)
    exact hc_false c (both_args_of_slot hck_t hck_1t)
  · -- both ∈ σ
    exfalso
    have hck_t : c ∈ ovars p (argW p k t) := arg_of_slot c t (hsig_c hkt_s)
    have hck_1t : c ∈ ovars p (argW p k (1 - t)) := arg_of_slot c (1-t) (hsig_c hckt_s)
    exact hc_false c (both_args_of_slot hck_t hck_1t)

/-- **`r ≤ 2` from the slot-separator bridge.**  If every family pair `x, y` (`|σ| ≥ 2`) has a live
`∧`-gate with their occupied slots opposite (`(k,t) ∈ slotOcc x`, `(k,1−t) ∈ slotOcc y`), then
`famMembers p σ` has at most two members.  Proof: `live_sep_both_extra` turns the `(a,b)` separator into
`(g,tg) = famExtra a`, `(g,1−tg) = famExtra b`, and the `(a,c)` separator supplies the slot data fed to
`caseI_slot_contra`. -/
theorem famMembers_card_le_two_of_slot_sep {p : Cslib.Circuits.Program signature n gc} (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {σ : Finset (Fin gc × Fin 2)} (hσ2 : 2 ≤ σ.card)
    (hsep : ∀ (x y : Fin n) (hx : x ∈ famMembers p σ) (hy : y ∈ famMembers p σ), x ≠ y →
      ∃ (k : Fin gc) (t : Fin 2), (p.lines k).op = GateOp.and ∧ Sum.inr k ∈ oleaves p o ∧
        (⟨k, t⟩ : Fin gc × Fin 2) ∈ slotOcc p x ∧ (⟨k, 1 - t⟩ : Fin gc × Fin 2) ∈ slotOcc p y) :
    (famMembers p σ).card ≤ 2 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := exists_three_distinct _ hcon
  -- pair (a,b)
  obtain ⟨g, tg, hgand, hglive, hga_t, hgb_t⟩ := hsep a b ha hb hab
  -- convert slot membership to argW membership
  have hga_arg : a ∈ ovars p (argW p g tg) := ((mem_slotOcc p a _).mp hga_t).2
  have hgb_arg : b ∈ ovars p (argW p g (1 - tg)) := ((mem_slotOcc p b _).mp hgb_t).2
  obtain ⟨hpa, hpb⟩ := live_sep_both_extra o hn hcomp ha hb hgand hglive hga_arg hgb_arg
  -- hpa : (g,tg) = famExtra ha ; hpb : (g,1-tg) = famExtra hb
  -- pair (a,c)
  obtain ⟨k, tk, hkand, hklive, hka_t, hkc_t⟩ := hsep a c ha hc hac
  -- slot membership into σ∪extra
  obtain ⟨-, hpa_spec⟩ := famExtra_spec ha
  obtain ⟨-, hpc_spec⟩ := famExtra_spec hc
  have hakt : (⟨k, tk⟩ : Fin gc × Fin 2) = famExtra ha ∨ (⟨k, tk⟩ : Fin gc × Fin 2) ∈ σ := by
    have : (⟨k, tk⟩ : Fin gc × Fin 2) ∈ insert (famExtra ha) σ := by rw [← hpa_spec]; exact hka_t
    exact Finset.mem_insert.mp this
  have hckt : (⟨k, 1 - tk⟩ : Fin gc × Fin 2) = famExtra hc ∨ (⟨k, 1 - tk⟩ : Fin gc × Fin 2) ∈ σ := by
    have : (⟨k, 1 - tk⟩ : Fin gc × Fin 2) ∈ insert (famExtra hc) σ := by rw [← hpc_spec]; exact hkc_t
    exact Finset.mem_insert.mp this
  -- Now apply caseI_slot_contra with g := g, α := tg. hpa : (g,tg)=famExtra ha, hpb : (g,1-tg)=famExtra hb.
  exact caseI_slot_contra o hn hcomp hσ2 ha hb hc hab hac hbc hpa.symm hpb.symm hkand hklive hakt hckt


/-! ### Case I (Cases I.1–I.3): three-member exclusion via minimal bad gates -/


/-- Helper: minimal-bad-gate descent, family-general form. -/
theorem min_bad_gate_gen {p : Cslib.Circuits.Program signature n gc} {x y : Fin n}
    {σ : Finset (Fin gc × Fin 2)} {sy : Fin gc × Fin 2}
    (hσx : σ ⊆ slotOcc p x) (hy_slots : slotOcc p y = insert sy σ)
    {m : Fin gc} (handm : (p.lines m).op = GateOp.and)
    (htrue : pval p (Wire.gate m) (bIndicator ({x, y} : Finset (Fin n))) = true)
    (hfalse : pval p (Wire.gate m) (bIndicator ({x} : Finset (Fin n))) = false)
    (hmin : ∀ m' : Fin gc, m'.val < m.val → (p.lines m').op = GateOp.and →
      pval p (Wire.gate m') (bIndicator ({x, y} : Finset (Fin n))) = false ∨
      pval p (Wire.gate m') (bIndicator ({x} : Finset (Fin n))) = true) :
    m = sy.1 ∧ y ∈ ovars p (argW p m sy.2) ∧
      pval p (argW p m sy.2) (bIndicator ({x} : Finset (Fin n))) = false := by
  classical
  obtain ⟨t, htf, htt⟩ := and_false_arg p handm hfalse htrue
  have hmw : wIdx (argW p m t) ≤ m.val := by
    fin_cases t
    · simpa [argW_zero] using wIdx_arg0_le p m
    · simpa [argW_one] using wIdx_arg1_le p m
  have hydes : y ∈ ovars p (argW p m t) :=
    arg_bad_descent p (argW p m t) m.val hmw (fun m' hlt handm' => hmin m' hlt handm') htt htf
  have hxnot : x ∉ ovars p (argW p m t) := by
    intro hxin
    have ht : pval p (argW p m t) (bIndicator ({x} : Finset (Fin n))) = true :=
      pval_true_of_mem p (argW p m t) x _ hxin (by simp [bIndicator_apply])
    rw [ht] at htf; exact absurd htf (by simp)
  have hmem : (⟨m, t⟩ : Fin gc × Fin 2) ∈ slotOcc p y := (mem_slotOcc p y _).mpr ⟨handm, hydes⟩
  rw [hy_slots, Finset.mem_insert] at hmem
  rcases hmem with e | e
  · have hm : m = sy.1 := congrArg Prod.fst e
    have ht : t = sy.2 := congrArg Prod.snd e
    subst hm; subst ht
    exact ⟨rfl, hydes, htf⟩
  · exfalso
    have hxmem : (⟨m, t⟩ : Fin gc × Fin 2) ∈ slotOcc p x := hσx e
    exact hxnot ((mem_slotOcc p x _).mp hxmem).2

/-- Helper: existence of a minimal bad AND-gate. -/
theorem exists_min_bad {p : Cslib.Circuits.Program signature n gc} (o : Wire n gc) {x y : Fin n}
    (hx : pval p o (bIndicator ({x} : Finset (Fin n))) = false)
    (hxy : pval p o (bIndicator ({x, y} : Finset (Fin n))) = true)
    (hyv : y ∉ ovars p o) :
    ∃ m : Fin gc, (p.lines m).op = GateOp.and ∧
      pval p (Wire.gate m) (bIndicator ({x, y} : Finset (Fin n))) = true ∧
      pval p (Wire.gate m) (bIndicator ({x} : Finset (Fin n))) = false ∧
      (∀ m' : Fin gc, m'.val < m.val → (p.lines m').op = GateOp.and →
        pval p (Wire.gate m') (bIndicator ({x, y} : Finset (Fin n))) = false ∨
        pval p (Wire.gate m') (bIndicator ({x} : Finset (Fin n))) = true) := by
  classical
  obtain ⟨m0, hand0, ht0, hf0⟩ := exists_bad_and p o hx hxy hyv
  set S : Finset (Fin gc) := Finset.univ.filter (fun m => (p.lines m).op = GateOp.and ∧
    pval p (Wire.gate m) (bIndicator ({x, y} : Finset (Fin n))) = true ∧
    pval p (Wire.gate m) (bIndicator ({x} : Finset (Fin n))) = false) with hS
  have hne : S.Nonempty := ⟨m0, by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hand0, ht0, hf0⟩⟩
  obtain ⟨m, hmS, hmmin⟩ := Finset.exists_min_image S (fun j => j.val) hne
  rw [hS, Finset.mem_filter] at hmS
  obtain ⟨_, handm, htm, hfm⟩ := hmS
  refine ⟨m, handm, htm, hfm, ?_⟩
  intro m' hlt hand'
  by_contra hc
  push Not at hc
  obtain ⟨ht', hf'⟩ := hc
  have ht'T : pval p (Wire.gate m') (bIndicator ({x, y} : Finset (Fin n))) = true := by
    cases hv : pval p (Wire.gate m') (bIndicator ({x, y} : Finset (Fin n))) <;> simp_all
  have hf'F : pval p (Wire.gate m') (bIndicator ({x} : Finset (Fin n))) = false := by
    cases hv : pval p (Wire.gate m') (bIndicator ({x} : Finset (Fin n))) <;> simp_all
  have hmem : m' ∈ S := by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hand', ht'T, hf'F⟩
  have := hmmin m' hmem; omega

/-- Helper: third family member avoids the shared extra gate. -/
theorem third_avoids_shared_gate {p : Cslib.Circuits.Program signature n gc} (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {σ : Finset (Fin gc × Fin 2)} {a b c : Fin n}
    (ha : a ∈ famMembers p σ) (hb : b ∈ famMembers p σ) (hc : c ∈ famMembers p σ)
    (hac : a ≠ c) (hbc : b ≠ c)
    {g : Fin gc} {α : Fin 2} (hpa : famExtra ha = (⟨g, α⟩ : Fin gc × Fin 2))
    (hpb : famExtra hb = (⟨g, 1 - α⟩ : Fin gc × Fin 2)) :
    c ∉ ovars p (argW p g 0) ∧ c ∉ ovars p (argW p g 1) := by
  classical
  obtain ⟨hfc_notin, hc_spec⟩ := famExtra_spec (p := p) hc
  have hfc_ne_a : famExtra hc ≠ famExtra ha := (famExtra_ne p o hn hcomp ha hc hac).symm
  have hfc_ne_b : famExtra hc ≠ famExtra hb := (famExtra_ne p o hn hcomp hb hc hbc).symm
  have key : ∀ t : Fin 2, c ∈ ovars p (argW p g t) → False := by
    intro t hct
    have handg : (p.lines g).op = GateOp.and := by
      have h := famExtra_gate_and ha; rw [hpa] at h; exact h
    have hmem : (⟨g, t⟩ : Fin gc × Fin 2) ∈ slotOcc p c :=
      (mem_slotOcc p c _).mpr ⟨handg, hct⟩
    rw [hc_spec, Finset.mem_insert] at hmem
    have hcases : (⟨g, t⟩ : Fin gc × Fin 2) = (⟨g, α⟩ : Fin gc × Fin 2) ∨
        (⟨g, t⟩ : Fin gc × Fin 2) = (⟨g, 1 - α⟩ : Fin gc × Fin 2) := by
      fin_cases t <;> fin_cases α <;> simp
    rcases hmem with e | e
    · rcases hcases with h' | h'
      · exact hfc_ne_a (by rw [← e, h', hpa])
      · exact hfc_ne_b (by rw [← e, h', hpb])
    · rcases hcases with h' | h'
      · rw [h', ← hpa] at e; exact (famExtra_spec ha).1 e
      · rw [h', ← hpb] at e; exact (famExtra_spec hb).1 e
  exact ⟨key 0, key 1⟩

/-- **Case I (Cases I.1–I.3):** three distinct family members, two of which have their
extra slots opposite in a common `∧`-gate `g`, are impossible in a `T_n^2` circuit. -/
theorem caseI_three_contra {p : Cslib.Circuits.Program signature n gc} (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {σ : Finset (Fin gc × Fin 2)} {a b c : Fin n}
    (ha : a ∈ famMembers p σ) (hb : b ∈ famMembers p σ) (hc : c ∈ famMembers p σ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {g : Fin gc} {α : Fin 2} (hpa : famExtra ha = (⟨g, α⟩ : Fin gc × Fin 2))
    (hpb : famExtra hb = (⟨g, 1 - α⟩ : Fin gc × Fin 2)) :
    False := by
  classical
  have hov : ovars p o = ∅ := ovars_output_empty p o hn hcomp
  have hova : a ∉ ovars p o := by rw [hov]; exact Finset.notMem_empty _
  have hovb : b ∉ ovars p o := by rw [hov]; exact Finset.notMem_empty _
  have hcf : pval p o (bIndicator ({c} : Finset (Fin n))) = false := by
    rw [hcomp]; exact threshold_two_one hn c
  have hcaf : pval p o (bIndicator ({c, a} : Finset (Fin n))) = true := by
    rw [hcomp]; exact threshold_two_two c a (Ne.symm hac)
  have hcbf : pval p o (bIndicator ({c, b} : Finset (Fin n))) = true := by
    rw [hcomp]; exact threshold_two_two c b (Ne.symm hbc)
  -- pair (c, a): minimal bad gate
  obtain ⟨ma, handma, htma, hfma, hminma⟩ := exists_min_bad o hcf hcaf hova
  have hca_spec := famExtra_spec ha
  have hsig_c : σ ⊆ slotOcc p c := by rw [(famExtra_spec hc).2]; exact Finset.subset_insert _ _
  obtain ⟨hma, haW, hαfalse⟩ :=
    min_bad_gate_gen (x := c) (y := a) (σ := σ) (sy := famExtra ha)
      hsig_c hca_spec.2 handma htma hfma hminma
  -- pair (c, b): minimal bad gate
  obtain ⟨mb, handmb, htmb, hfmb, hminmb⟩ := exists_min_bad o hcf hcbf hovb
  have hcb_spec := famExtra_spec hb
  obtain ⟨hmb, hbW, hβfalse⟩ :=
    min_bad_gate_gen (x := c) (y := b) (σ := σ) (sy := famExtra hb)
      hsig_c hcb_spec.2 handmb htmb hfmb hminmb
  -- ma = g and mb = g ; sy.2 = α resp 1-α
  have hma_g : ma = g := hma.trans (congrArg Prod.fst hpa)
  have hmb_g : mb = g := hmb.trans (congrArg Prod.fst hpb)
  have hα : (famExtra ha).2 = α := by rw [hpa]
  have hβ : (famExtra hb).2 = 1 - α := by rw [hpb]
  have hα' : (famExtra ha).2 = α := hα
  have hβ' : (famExtra hb).2 = 1 - α := hβ
  have hgand : (p.lines g).op = GateOp.and := by rw [← hma_g]; exact handma
  have htma_g : pval p (Wire.gate g) (bIndicator ({c, a} : Finset (Fin n))) = true := by
    rw [← hma_g]; exact htma
  have haW' : a ∈ ovars p (argW p g α) := by rw [← hα', ← hma_g]; exact haW
  have hβfalse' : pval p (argW p g (1 - α)) (bIndicator ({c} : Finset (Fin n))) = false := by
    rw [← hβ', ← hmb_g]; exact hβfalse
  have hminma_g : ∀ m' : Fin gc, m'.val < g.val → (p.lines m').op = GateOp.and →
      pval p (Wire.gate m') (bIndicator ({c, a} : Finset (Fin n))) = false ∨
      pval p (Wire.gate m') (bIndicator ({c} : Finset (Fin n))) = true := by
    intro m' hlt hand''
    exact hminma m' (by rw [hma_g]; exact hlt) hand''
  -- g is AND, so true@{c,a} gives both args true
  have hargW_true : pval p (argW p g (1 - α)) (bIndicator ({c, a} : Finset (Fin n))) = true := by
    have h := htma_g
    rw [pval_gate_and p g hgand, Bool.and_eq_true] at h
    have h0 : pval p (argW p g 0) (bIndicator ({c, a} : Finset (Fin n))) = true := by
      simpa [argW_zero] using h.1
    have h1 : pval p (argW p g 1) (bIndicator ({c, a} : Finset (Fin n))) = true := by
      simpa [argW_one] using h.2
    have : (1 - α) = 0 ∨ (1 - α) = 1 := by fin_cases α <;> simp
    rcases this with hh | hh <;> rw [hh] <;> assumption
  -- descent on argW g (1-α): forces a ∈ ovars
  obtain hv | ⟨m', hlt, hand', ht', hf'⟩ :=
    wire_bad_descent p (argW p g (1 - α)) hargW_true hβfalse'
  · -- a ∈ ovars(argW g (1-α)); with a ∈ ovars(argW g α): both args
    have a10 : (⟨g, α⟩ : Fin gc × Fin 2) ∈ slotOcc p a := (mem_slotOcc p a _).mpr ⟨hgand, haW'⟩
    have a1 : (⟨g, 1 - α⟩ : Fin gc × Fin 2) ∈ slotOcc p a := (mem_slotOcc p a _).mpr ⟨hgand, hv⟩
    rw [hca_spec.2, Finset.mem_insert] at a1
    have hgβ_in_σ : (⟨g, 1 - α⟩ : Fin gc × Fin 2) ∈ σ := by
      rcases a1 with e | e
      · exfalso
        have hαeq : α = 1 - α := by
          have := congrArg Prod.snd e
          rw [hpa] at this
          exact this.symm
        exact one_sub_self_fin2 α hαeq
      · exact e
    -- σ ⊆ slotOcc c, so c ∈ ovars(argW g (1-α))
    have hc_slot : (⟨g, 1 - α⟩ : Fin gc × Fin 2) ∈ slotOcc p c := hsig_c hgβ_in_σ
    have hcW : c ∈ ovars p (argW p g (1 - α)) := ((mem_slotOcc p c _).mp hc_slot).2
    -- but third_avoids says c ∉ ovars(argW g 0) and ∉ argW g 1
    have havoid := third_avoids_shared_gate o hn hcomp ha hb hc hac hbc hpa hpb
    have : (1 - α) = 0 ∨ (1 - α) = 1 := by fin_cases α <;> simp
    rcases this with h | h
    · rw [h] at hcW; exact havoid.1 hcW
    · rw [h] at hcW; exact havoid.2 hcW
  · -- smaller bad gate for (c,a), contradicting minimality of ma = g
    exfalso
    have hwle : wIdx (argW p g (1 - α)) ≤ g.val := by
      have : ∀ t : Fin 2, wIdx (argW p g t) ≤ g.val := by
        intro t; fin_cases t
        · simpa [argW_zero] using wIdx_arg0_le p g
        · simpa [argW_one] using wIdx_arg1_le p g
      exact this (1 - α)
    have hltg : m'.val < g.val := by
      have := hlt; omega
    have : m'.val < ma.val := by rw [hma_g]; exact hltg
    have := hminma m' this hand'
    rcases this with h | h
    · rw [h] at ht'; exact absurd ht' (by simp)
    · rw [h] at hf'; exact absurd hf' (by simp)




/-- If both `(k,0)` and `(k,1)` lie in `slotOcc p w = insert e σ`, then `(k,0) ∈ σ` or `(k,1) ∈ σ`
(they are two distinct slots, so they cannot both be the single extra `e`). -/
theorem one_arg_in_sigma {p : Cslib.Circuits.Program signature n gc} {σ : Finset (Fin gc × Fin 2)}
    {w : Fin n} {e : Fin gc × Fin 2} {k : Fin gc}
    (h : slotOcc p w = insert e σ)
    (h0 : (⟨k,0⟩ : Fin gc × Fin 2) ∈ slotOcc p w) (h1 : (⟨k,1⟩ : Fin gc × Fin 2) ∈ slotOcc p w) :
    (⟨k,0⟩ : Fin gc × Fin 2) ∈ σ ∨ (⟨k,1⟩ : Fin gc × Fin 2) ∈ σ := by
  rw [h] at h0 h1
  by_contra hc
  push Not at hc
  obtain ⟨hc0, hc1⟩ := hc
  rw [Finset.mem_insert] at h0 h1
  rcases h0 with e0 | e0
  · rcases h1 with e1 | e1
    · rw [← e0] at e1; simp at e1
    · exact hc1 e1
  · exact hc0 e0

/-- **Slot-separator bridge.**  For two distinct family members `x, y`, there is an `∧`-gate `k` with
their `∧`-slots opposite: `(k,t) ∈ slotOcc x`, `(k,1−t) ∈ slotOcc y`.  (This is the `T_n^2`-semantic
step via the minimal true `∧`-gate `exists_min_and_true` and `min_gate_arg_var`; the gate `k` may be
dead, which already suffices for the slot opposition.) -/
theorem slot_sep_of_family {p : Cslib.Circuits.Program signature n gc} (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {σ : Finset (Fin gc × Fin 2)} {x y : Fin n} (hxy : x ≠ y)
    (hx : x ∈ famMembers p σ) (hy : y ∈ famMembers p σ) :
    ∃ (k : Fin gc) (t : Fin 2), (p.lines k).op = GateOp.and ∧
      (⟨k, t⟩ : Fin gc × Fin 2) ∈ slotOcc p x ∧ (⟨k, 1 - t⟩ : Fin gc × Fin 2) ∈ slotOcc p y := by
  classical
  obtain ⟨-, hpx⟩ := famExtra_spec hx
  obtain ⟨-, hpy⟩ := famExtra_spec hy
  have hsig_y : σ ⊆ slotOcc p y := by rw [hpy]; exact Finset.subset_insert _ _
  have hsig_x : σ ⊆ slotOcc p x := by rw [hpx]; exact Finset.subset_insert _ _
  obtain ⟨k, handk, htruek, hkmin⟩ := exists_min_and_true p o hcomp hxy
  have h0 := min_gate_arg_var p handk hkmin htruek 0
  have h1 := min_gate_arg_var p handk hkmin htruek 1
  have slot_of : ∀ (w : Fin n) (u : Fin 2), w ∈ ovars p (argW p k u) →
      (⟨k,u⟩ : Fin gc × Fin 2) ∈ slotOcc p w :=
    fun w u hwu => (mem_slotOcc p w ⟨k,u⟩).mpr ⟨handk, hwu⟩
  rcases h0 with hx0 | hy0 <;> rcases h1 with hx1 | hy1
  · rcases one_arg_in_sigma hpx (slot_of x 0 hx0) (slot_of x 1 hx1) with hs0 | hs1
    · exact ⟨k, 1, handk, slot_of x 1 hx1, hsig_y hs0⟩
    · exact ⟨k, 0, handk, slot_of x 0 hx0, hsig_y hs1⟩
  · exact ⟨k, 0, handk, slot_of x 0 hx0, slot_of y 1 hy1⟩
  · exact ⟨k, 1, handk, slot_of x 1 hx1, slot_of y 0 hy0⟩
  · rcases one_arg_in_sigma hpy (slot_of y 0 hy0) (slot_of y 1 hy1) with hs0 | hs1
    · exact ⟨k, 0, handk, hsig_x hs0, slot_of y 1 hy1⟩
    · exact ⟨k, 1, handk, hsig_x hs1, slot_of y 0 hy0⟩





/-- If two family members `a, b` have their extras in the same gate slot `(g, α) = (g, β)`, then they
are twins (`slotOcc a = slotOcc b`), impossible.  Hence same-gate extras are **opposite** args. -/
theorem same_gate_extras_opposite {p : Cslib.Circuits.Program signature n gc} (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {σ : Finset (Fin gc × Fin 2)} {a b : Fin n}
    (ha : a ∈ famMembers p σ) (hb : b ∈ famMembers p σ) (hab : a ≠ b)
    (heq : (famExtra ha).1 = (famExtra hb).1) :
    (famExtra ha).2 ≠ (famExtra hb).2 := by
  intro h2eq
  apply famExtra_ne p o hn hcomp ha hb hab
  rw [Prod.ext_iff]
  exact ⟨heq, h2eq⟩

/-- Same-gate extras are opposite arguments: write `famExtra ha = (g,α)` and `famExtra hb = (g,1-α)`. -/
theorem famExtra_opposite_form {p : Cslib.Circuits.Program signature n gc} (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {σ : Finset (Fin gc × Fin 2)} {a b : Fin n}
    (ha : a ∈ famMembers p σ) (hb : b ∈ famMembers p σ) (hab : a ≠ b)
    (heq : (famExtra ha).1 = (famExtra hb).1) :
    ∃ (g : Fin gc) (α : Fin 2), famExtra ha = (⟨g, α⟩ : Fin gc × Fin 2) ∧
      famExtra hb = (⟨g, 1 - α⟩ : Fin gc × Fin 2) := by
  have h2ne : (famExtra ha).2 ≠ (famExtra hb).2 := same_gate_extras_opposite o hn hcomp ha hb hab heq
  refine ⟨(famExtra ha).1, (famExtra ha).2, rfl, ?_⟩
  rw [Prod.ext_iff]
  refine ⟨heq.symm, ?_⟩
  have hcases : ∀ u v : Fin 2, u ≠ v → v = 1 - u := by
    intro u v huv; fin_cases u <;> fin_cases v <;> first | rfl | exact absurd rfl huv
  exact hcases _ _ h2ne

/-- **Case-I collapse (`hcollapse`):** in a `T_n^2` circuit, if two distinct family members put
their extras in a common `∧`-gate, then the family has at most two members.  This is 
Case I, obtained from `caseI_three_contra`. -/
theorem hcollapse_of_caseI {p : Cslib.Circuits.Program signature n gc} (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {σ : Finset (Fin gc × Fin 2)}
    (a b : Fin n) (ha : a ∈ famMembers p σ) (hb : b ∈ famMembers p σ) (hab : a ≠ b)
    (heq : (famExtra ha).1 = (famExtra hb).1) :
    (famMembers p σ).card ≤ 2 := by
  classical
  obtain ⟨g, α, hpa, hpb⟩ := famExtra_opposite_form o hn hcomp ha hb hab heq
  by_contra hcon
  push Not at hcon
  -- choose a third family member c distinct from a and b
  have hcard3 : 3 ≤ (famMembers p σ).card := hcon
  have haF : a ∈ famMembers p σ := ha
  have hbF : b ∈ famMembers p σ := hb
  -- there exists c ∈ F with c ≠ a and c ≠ b
  have hsub : ({a, b} : Finset (Fin n)) ⊆ famMembers p σ := by
    intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exacts [ha, hb]
  have hpair : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  rw [hpair] at hsdiff
  have hpos : 0 < (famMembers p σ \ {a, b}).card := by omega
  obtain ⟨c, hc_sdiff⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff] at hc_sdiff
  obtain ⟨hc, hcnotin⟩ := hc_sdiff
  have hcnea : a ≠ c := by
    intro h; exact hcnotin (by rw [h]; exact Finset.mem_insert_self _ _)
  have hcneb : b ≠ c := by
    intro h; exact hcnotin (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact caseI_three_contra o hn hcomp ha hb hc hab hcnea hcneb hpa hpb



/-! ### Multiplicity (slot) matrix extraction: the paper's matrix `Aᵀ` and its cost -/


/-- If the circuit has a **unique** `∧`-gate `g`, then an argument wire of `g` that is `true` at `x`
has some `ovars` variable true at `x` (its only `∧`-leaf is `g` itself, impossible below an argument). -/
theorem argW_of_unique_and {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    {g : Fin gc} (handg : (p.lines g).op = GateOp.and)
    (huniq : ∀ m, (p.lines m).op = GateOp.and → m = g)
    (t : Fin 2) (x : Fin n → Bool)
    (hp : pval p (argW p g t) x = true) :
    ∃ j, j ∈ ovars p (argW p g t) ∧ x j = true := by
  obtain ⟨L, hL, hval⟩ := (expand p (argW p g t) x).mp hp
  rcases L with j | m
  · exact ⟨j, (mem_ovars p (argW p g t) j).mpr hL, hval⟩
  · exfalso
    have handm : (p.lines m).op = GateOp.and := oleaves_inr_is_and p (argW p g t) m hL
    have hmg : m = g := huniq m handm
    have hlt : m.val < wIdx (argW p g t) := oleaves_inr_lt p (argW p g t) m hL
    have hle : wIdx (argW p g t) ≤ g.val := by
      fin_cases t
      · simpa [argW_zero] using wIdx_arg0_le p g
      · simpa [argW_one] using wIdx_arg1_le p g
    omega


/-! ###  `L > 1`: a `T_n^2` circuit (`3 ≤ n`) has at least two `∧`-gates

The final step of paragraph (v) uses `L > 1` ("otherwise `T_n^2 = ⋁ x_i · ⋁ x_j`, not the case for
`n ≥ 3`") to convert `r ≤ 2` into `r ≤ L`.  We prove the underlying integer fact `2 ≤ #∧` directly:
with exactly one `∧`-gate `g`, every OR-gate output is a `∨`-sum of inputs, the whole circuit computes
the single conjunction `(∨_{i∈I} x_i) ∧ (∨_{j∈J} x_j)`, and `T_n^2` with `n ≥ 3` is not of this shape. -/

/-- A `T_n^2` circuit (`2 ≤ n`) has at least one `∧`-gate (an `∧`-gate is an OR-leaf of the output at
the weight-`2` point `{a,b}`). -/
theorem one_le_andCard {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (h2 : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) :
    1 ≤ andCard p := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; exact absurd (congrArg Fin.val h) (by simp [a, b])
  obtain ⟨k, hkand, -, -⟩ := exists_min_and_true p o hcomp hab
  have hmem : k ∈ (ThreshMon.Lin.Circuit.Counting.andGateSet p) := by
    unfold ThreshMon.Lin.Circuit.Counting.andGateSet
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hkand⟩
  have : 0 < (ThreshMon.Lin.Circuit.Counting.andGateSet p).card := Finset.card_pos.mpr ⟨k, hmem⟩
  rw [ThreshMon.Lin.Circuit.Counting.andGateSet_card] at this
  omega

/-- **`L > 1`.**  A `T_n^2` circuit with `3 ≤ n` has at least two `∧`-gates. -/
theorem two_le_andCard {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (h3 : 3 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) :
    2 ≤ andCard p := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 := one_le_andCard p o (by omega) hcomp
  have hone : andCard p = 1 := by omega
  have hset1 : (ThreshMon.Lin.Circuit.Counting.andGateSet p).card = 1 := by
    rw [ThreshMon.Lin.Circuit.Counting.andGateSet_card]; exact hone
  obtain ⟨g, hgset⟩ := Finset.card_eq_one.mp hset1
  have hgand : (p.lines g).op = GateOp.and := by
    have : g ∈ ThreshMon.Lin.Circuit.Counting.andGateSet p := by rw [hgset]; exact Finset.mem_singleton_self g
    unfold ThreshMon.Lin.Circuit.Counting.andGateSet at this; rw [Finset.mem_filter] at this; exact this.2
  have huniq : ∀ m, (p.lines m).op = GateOp.and → m = g := by
    intro m handm
    have hmem : m ∈ ThreshMon.Lin.Circuit.Counting.andGateSet p := by
      unfold ThreshMon.Lin.Circuit.Counting.andGateSet; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, handm⟩
    rw [hgset, Finset.mem_singleton] at hmem; exact hmem
  have hov : ovars p o = ∅ := ovars_output_empty p o (by omega) hcomp
  have hgov : Sum.inr g ∈ oleaves p o := by
    have hout : pval p o (bIndicator ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n))) = true := by
      rw [hcomp, threshold_two_two]; intro h; exact absurd (congrArg Fin.val h) (by simp)
    obtain ⟨i, hiL, -⟩ := (pval_output_iff p o hov _).mp hout
    have handi : (p.lines i).op = GateOp.and := oleaves_inr_is_and p o i hiL
    rw [show i = g from huniq i handi] at hiL; exact hiL
  set I := ovars p (argW p g 0) with hI
  set J := ovars p (argW p g 1) with hJ
  have hout_iff : ∀ x, pval p o x = true ↔ pval p (Wire.gate g) x = true := by
    intro x
    constructor
    · intro hp
      obtain ⟨i, hiL, hival⟩ := (pval_output_iff p o hov _).mp hp
      have handi : (p.lines i).op = GateOp.and := oleaves_inr_is_and p o i hiL
      have hig : i = g := huniq i handi
      rw [hig] at hival
      exact hival
    · intro hg
      exact output_true_of_orleaf p o g x hgov hg
  have hdisj : ∀ v, v ∈ I → v ∈ J → False := by
    intro v hvI hvJ
    have hg : pval p (Wire.gate g) (bIndicator ({v} : Finset (Fin n))) = true :=
      gate_true_of_both_args p g hgand hvI hvJ
    have ho : pval p o (bIndicator ({v} : Finset (Fin n))) = true := (hout_iff _).mpr hg
    rw [hcomp, threshold_two_one (by omega) v] at ho; exact absurd ho (by simp)
  have hcover : ∀ v, v ∈ I ∨ v ∈ J := by
    intro v
    by_contra hc
    push Not at hc
    obtain ⟨hvI, hvJ⟩ := hc
    have hHj : ∀ (m : Fin gc) (a : Wire n gc), (a = arg0 p m ∨ a = arg1 p m) →
        (p.lines m).op = GateOp.and → v ∉ ovars p a := by
      intro m a ham handm
      have hmg : m = g := huniq m handm
      subst hmg
      rcases ham with rfl | rfl
      · exact hvI
      · exact hvJ
    have hvo : v ∉ ovars p o := by rw [hov]; exact Finset.notMem_empty v
    have hind : ∀ x : Fin n → Bool, ∀ b : Bool, pval p o x = pval p o (Function.update x v b) :=
      indep p v hHj o hvo
    exact not_inert p o h3 hcomp v (fun z => hind z (!z v))
  have hIifJ : (Fintype.card (Fin n)) ≤ I.card + J.card := by
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ I ∪ J := by
      intro v _; exact Finset.mem_union.mpr (hcover v)
    calc Fintype.card (Fin n) = (Finset.univ : Finset (Fin n)).card := by rw [Finset.card_univ]
      _ ≤ (I ∪ J).card := Finset.card_le_card hsub
      _ ≤ I.card + J.card := Finset.card_union_le _ _
  rw [Fintype.card_fin] at hIifJ
  have key : ∀ a b, a ∈ I → b ∈ I → a ≠ b → False := by
    intro a b ha hb hab
    have hoab : pval p o (bIndicator ({a, b} : Finset (Fin n))) = true := by
      rw [hcomp, threshold_two_two a b hab]
    have hgab : pval p (Wire.gate g) (bIndicator ({a, b} : Finset (Fin n))) = true := (hout_iff _).mp hoab
    have harg1 : pval p (argW p g 1) (bIndicator ({a, b} : Finset (Fin n))) = true := by
      have := hgab; rw [pval_gate_and p g hgand, Bool.and_eq_true] at this; exact this.2
    obtain ⟨j, hjJ, hxj⟩ := argW_of_unique_and p hgand huniq 1 _ harg1
    rw [bIndicator_apply, decide_eq_true_eq] at hxj
    rcases Finset.mem_insert.mp hxj with e | e
    · rw [← e] at ha; exact hdisj j ha hjJ
    · rw [Finset.mem_singleton] at e; rw [← e] at hb; exact hdisj j hb hjJ
  have keyJ : ∀ a b, a ∈ J → b ∈ J → a ≠ b → False := by
    intro a b ha hb hab
    have hoab : pval p o (bIndicator ({a, b} : Finset (Fin n))) = true := by
      rw [hcomp, threshold_two_two a b hab]
    have hgab : pval p (Wire.gate g) (bIndicator ({a, b} : Finset (Fin n))) = true := (hout_iff _).mp hoab
    have harg0 : pval p (argW p g 0) (bIndicator ({a, b} : Finset (Fin n))) = true := by
      have := hgab; rw [pval_gate_and p g hgand, Bool.and_eq_true] at this; exact this.1
    obtain ⟨j, hjI, hxj⟩ := argW_of_unique_and p hgand huniq 0 _ harg0
    rw [bIndicator_apply, decide_eq_true_eq] at hxj
    rcases Finset.mem_insert.mp hxj with e | e
    · rw [← e] at ha; exact hdisj j hjI ha
    · rw [Finset.mem_singleton] at e; rw [← e] at hb; exact hdisj j hjI hb
  have h2 : 2 ≤ I.card ∨ 2 ≤ J.card := by omega
  rcases h2 with hI2 | hJ2
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hI2
    exact key a b ha hb hab
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hJ2
    exact keyJ a b ha hb hab


open ThreshMon.Lin.Circuit.Counting

/-- Order-isomorphism enumerating the `∧`-gates. -/
noncomputable def andGateIso {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Fin (andGateSet p).card ≃o ↥(andGateSet p) := (andGateSet p).orderIsoOfFin rfl


/-- **`|σ| = 1` gives the paper's family bound `r ≤ L`.**  With `σ = {s0}` the family has at most two
members (`famMembers_card_le_two_of_singleton`), and a `T_n^2` circuit (`3 ≤ n`) has `L = #∧ ≥ 2`
(`two_le_andCard`), so `r ≤ 2 ≤ L`. -/
theorem famMembers_singleton_card_le_andCard {n gc : ℕ}
    (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (h3 : 3 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    (s0 : Fin gc × Fin 2) :
    (famMembers p ({s0} : Finset (Fin gc × Fin 2))).card ≤ andCard p := by
  have h2 := famMembers_card_le_two_of_singleton p o (by omega) hcomp s0
  have hL := two_le_andCard p o h3 hcomp
  omega

/-- **General family bound from the "Case-I collapse" hypothesis.**  If whenever two distinct family
members put their extras in a *common* gate the whole family has at most two members, then the family
has at most `#∧` members: either all extras are in distinct gates (`famMembers_card_le_andCard_of_distinct_gates`),
or two share a gate and the family is `≤ 2 ≤ L` (`two_le_andCard`).  This isolates Case I as
the single residual hypothesis `hcollapse`. -/
theorem famMembers_card_le_andCard_of_dichotomy
    (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    (h3 : 3 ≤ n)
    {σ : Finset (Fin gc × Fin 2)}
    (hcollapse : ∀ (a b : Fin n) (ha : a ∈ famMembers p σ) (hb : b ∈ famMembers p σ), a ≠ b →
      (famExtra ha).1 = (famExtra hb).1 → (famMembers p σ).card ≤ 2) :
    (famMembers p σ).card ≤ andCard p := by
  classical
  by_cases hcol : ∃ (a b : Fin n) (ha : a ∈ famMembers p σ) (hb : b ∈ famMembers p σ),
      a ≠ b ∧ (famExtra ha).1 = (famExtra hb).1
  · obtain ⟨a, b, ha, hb, hab, heq⟩ := hcol
    have hle2 := hcollapse a b ha hb hab heq
    have hL := two_le_andCard p o h3 hcomp
    omega
  · push Not at hcol
    exact famMembers_card_le_andCard_of_distinct_gates (fun a b ha hb hab => hcol a b ha hb hab)

theorem famMembers_empty_card_le_one {n gc : ℕ}
    (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (h3 : 3 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) :
    (famMembers p (∅ : Finset (Fin gc × Fin 2))).card ≤ 1 := by
  classical
  have hsub : famMembers p (∅ : Finset (Fin gc × Fin 2)) ⊆ unitVars p := by
    intro j hj
    rw [mem_famMembers] at hj
    obtain ⟨s, -, hocc⟩ := hj
    rw [unitVars_eq_weight_one]
    rw [hocc, Finset.card_insert_of_notMem, Finset.card_empty]
    intro h; exact absurd h (Finset.notMem_empty s)
  calc (famMembers p (∅ : Finset (Fin gc × Fin 2))).card ≤ (unitVars p).card := Finset.card_le_card hsub
    _ ≤ 1 := unitVars_card_le_one p o h3 hcomp


theorem famMembers_card_le_andCard
    (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    (h3 : 3 ≤ n)
    (hcollapse : ∀ {σ : Finset (Fin gc × Fin 2)}, 2 ≤ σ.card →
      ∀ (a b : Fin n) (ha : a ∈ famMembers p σ) (hb : b ∈ famMembers p σ), a ≠ b →
        (famExtra ha).1 = (famExtra hb).1 → (famMembers p σ).card ≤ 2)
    (σ : Finset (Fin gc × Fin 2)) :
    (famMembers p σ).card ≤ andCard p := by
  classical
  have hL := two_le_andCard p o h3 hcomp
  rcases Nat.lt_or_ge σ.card 2 with hlt | hge
  · -- σ.card ≤ 1
    interval_cases hc : σ.card
    · -- σ = ∅
      have hempty : σ = (∅ : Finset (Fin gc × Fin 2)) := Finset.card_eq_zero.mp hc
      rw [hempty]
      have := famMembers_empty_card_le_one p o h3 hcomp
      omega
    · obtain ⟨s0, rfl⟩ := Finset.card_eq_one.mp hc
      exact famMembers_singleton_card_le_andCard p o h3 hcomp s0
  · exact famMembers_card_le_andCard_of_dichotomy p o hn hcomp h3
      (fun a b ha hb hab heq => hcollapse hge a b ha hb hab heq)

/-- **Paragraph (v): the family bound `r ≤ L`, unconditionally.**  For every `σ`, the number of rows
`σ ∨ e` of `Aᵀ = slotMat` is at most `L = #∧`-gates.  The `|σ| ≤ 1` case is immediate (`σ = ∅` gives
`≤ 1`, `σ = {s₀}` gives `≤ 2 ≤ L`); the general `|σ| ≥ 2` case splits by the dichotomy
`famMembers_card_le_andCard_of_dichotomy`, whose Case-I branch is discharged unconditionally by the
proved Case-I contradiction `hcollapse_of_caseI`. -/
theorem famMembers_card_le_andCard_uncond
    (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    (h3 : 3 ≤ n)
    (σ : Finset (Fin gc × Fin 2)) :
    (famMembers p σ).card ≤ andCard p :=
  famMembers_card_le_andCard p o hn hcomp h3
    (fun {_σ} _hσ a b ha hb hab heq => hcollapse_of_caseI o hn hcomp a b ha hb hab heq) σ

theorem collapse_via_live_sep
    (p : Cslib.Circuits.Program signature n gc) (o : Wire n gc)
    (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x)
    {σ : Finset (Fin gc × Fin 2)} (hσ2 : 2 ≤ σ.card)
    {a b c : Fin n} (ha : a ∈ famMembers p σ) (hb : b ∈ famMembers p σ) (hc : c ∈ famMembers p σ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {g : Fin gc} {α : Fin 2} (hpa : famExtra ha = (⟨g, α⟩ : Fin gc × Fin 2))
    (hpb : famExtra hb = (⟨g, 1 - α⟩ : Fin gc × Fin 2))
    (hlivesep : ∃ (k : Fin gc) (t : Fin 2), (p.lines k).op = GateOp.and ∧ Sum.inr k ∈ oleaves p o ∧
      (⟨k, t⟩ : Fin gc × Fin 2) ∈ slotOcc p a ∧ (⟨k, 1 - t⟩ : Fin gc × Fin 2) ∈ slotOcc p c) :
    False := by
  classical
  obtain ⟨k, t, hkand, hklive, hka, hkc⟩ := hlivesep
  obtain ⟨-, hpa_slot⟩ := famExtra_spec ha
  obtain ⟨-, hpc_slot⟩ := famExtra_spec hc
  have hakt : (⟨k, t⟩ : Fin gc × Fin 2) = famExtra ha ∨ (⟨k, t⟩ : Fin gc × Fin 2) ∈ σ := by
    have : (⟨k, t⟩ : Fin gc × Fin 2) ∈ insert (famExtra ha) σ := by rw [← hpa_slot]; exact hka
    exact Finset.mem_insert.mp this
  have hckt : (⟨k, 1 - t⟩ : Fin gc × Fin 2) = famExtra hc ∨ (⟨k, 1 - t⟩ : Fin gc × Fin 2) ∈ σ := by
    have : (⟨k, 1 - t⟩ : Fin gc × Fin 2) ∈ insert (famExtra hc) σ := by rw [← hpc_slot]; exact hkc
    exact Finset.mem_insert.mp this
  exact caseI_slot_contra o hn hcomp hσ2 ha hb hc hab hac hbc hpa hpb hkand hklive hakt hckt


theorem andGateIso_and {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (k : Fin (andGateSet p).card) : (p.lines ((andGateIso p k).1)).op = GateOp.and := by
  classical
  have hmem := (andGateIso p k).2
  unfold andGateSet at hmem
  rw [Finset.mem_filter] at hmem
  exact hmem.2

/-- The paper's multiplicity matrix `Aᵀ` of `∧`-argument sums: rows are the `n` variables, columns
are the `2L` `∧`-argument slots `(k,α)` (flattened by `finProdFinEquiv`); entry `j,(k,α) = true` iff
`j ∈ ovars (argW (andGateIso k) α)`.  This is `slotMat` restricted to its `∧`-columns. -/
noncomputable def slotMatT {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Lin.BMat n ((andGateSet p).card * 2) := by
  classical
  exact fun j sl =>
    if slotHas p j ⟨(andGateIso p ((finProdFinEquiv (m := (andGateSet p).card) (n := 2)).symm sl).1).1,
        ((finProdFinEquiv (m := (andGateSet p).card) (n := 2)).symm sl).2⟩ then true else false

theorem slotMatT_true_iff {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (j : Fin n) (k : Fin (andGateSet p).card) (alpha : Fin 2) :
    slotMatT p j (finProdFinEquiv (k, alpha)) = true ↔
      slotHas p j ⟨(andGateIso p k).1, alpha⟩ := by
  classical
  unfold slotMatT
  rw [Equiv.symm_apply_apply]
  by_cases h : slotHas p j ⟨(andGateIso p k).1, alpha⟩
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]; exact ⟨fun hh => absurd hh (by simp), fun hh => absurd hh h⟩

/-- The total reindexing map from a `(gate, α)` slot to its `∧`-slot column. -/
noncomputable def slotCol {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (hpos : 0 < (andGateSet p).card) (s : Fin gc × Fin 2) : Fin ((andGateSet p).card * 2) := by
  classical
  exact if h : (p.lines s.1).op = GateOp.and then
      finProdFinEquiv (m := (andGateSet p).card) (n := 2)
        ((andGateIso p).symm ⟨s.1, by
          unfold andGateSet; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩⟩, s.2)
    else ⟨0, by omega⟩

theorem slotCol_spec {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (hpos : 0 < (andGateSet p).card) (j : Fin n) {s : Fin gc × Fin 2} (hs : slotHas p j s) :
    slotMatT p j (slotCol p hpos s) = true := by
  classical
  obtain ⟨k, alpha⟩ := s
  unfold slotCol
  rw [dif_pos hs.1]
  apply (slotMatT_true_iff p j _ alpha).mpr
  have hk : (andGateIso p ((andGateIso p).symm ⟨k, by
      unfold andGateSet; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hs.1⟩⟩)).1 = k := by
    rw [OrderIso.apply_symm_apply]
  rw [hk]; exact hs

theorem rowSupport_slotMatT {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (hpos : 0 < (andGateSet p).card) (j : Fin n) :
    ThreshMon.Lin.rowSupport (slotMatT p) j
      = (slotOcc p j).image (slotCol p hpos) := by
  classical
  ext sl
  rw [ThreshMon.Lin.mem_rowSupport, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨⟨k, alpha⟩, hk⟩ := (finProdFinEquiv (m := (andGateSet p).card) (n := 2)).surjective sl
    subst hk
    have hs : slotHas p j ⟨(andGateIso p k).1, alpha⟩ := (slotMatT_true_iff p j k alpha).mp h
    refine ⟨⟨(andGateIso p k).1, alpha⟩, (mem_slotOcc p j _).mpr hs, ?_⟩
    unfold slotCol
    rw [dif_pos hs.1]
    have e : ((andGateIso p).symm ⟨(andGateIso p k).1, by
        unfold andGateSet; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hs.1⟩⟩) = k := by
      apply (andGateIso p).injective
      rw [OrderIso.apply_symm_apply]
    rw [e]
  · rintro ⟨s, hs, hsc⟩
    rw [← hsc]; exact slotCol_spec p hpos j ((mem_slotOcc p j s).mp hs)

theorem slotCol_injOn {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (hpos : 0 < (andGateSet p).card) (j : Fin n) :
    Set.InjOn (slotCol p hpos) (↑(slotOcc p j)) := by
  classical
  intro s hs s' hs' heq
  obtain ⟨k, alpha⟩ := s
  obtain ⟨k', alpha'⟩ := s'
  have hs1 : (p.lines k).op = GateOp.and := (mem_slotOcc p j _).mp hs |>.1
  have hs1' : (p.lines k').op = GateOp.and := (mem_slotOcc p j _).mp hs' |>.1
  unfold slotCol at heq
  rw [dif_pos hs1, dif_pos hs1'] at heq
  obtain ⟨e1, e2⟩ := Prod.mk.inj (finProdFinEquiv.injective heq)
  have e1' : ((andGateIso p) ((andGateIso p).symm ⟨k, by
      unfold andGateSet; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hs1⟩⟩)).1
      = ((andGateIso p) ((andGateIso p).symm ⟨k', by
      unfold andGateSet; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hs1'⟩⟩)).1 := by rw [e1]
  rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at e1'
  exact Prod.ext e1' e2

/-- **The weight of row `j` of `Aᵀ = slotMatT` is `|slotOcc j|`** — the correspondence between the
paper's matrix-`Aᵀ` row weights and the slot-occurrence counts.  Hence the `q ≤ 1` / `p ≤ 2L − q`
conclusions on `slotMatT` are exactly the paper's paragraph-(iv)/(v) bounds. -/
theorem card_rowSupport_slotMatT {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (hpos : 0 < (andGateSet p).card) (j : Fin n) :
    (ThreshMon.Lin.rowSupport (slotMatT p) j).card = (slotOcc p j).card := by
  rw [rowSupport_slotMatT p hpos]
  exact Finset.card_image_of_injOn (slotCol_injOn p hpos j)

/-- The slot matrix `A = (Aᵀ)ᵀ` : rows are `∧`-slots, columns are variables (the matrix `hrefined`
consumes).  Row `finProdFinEquiv (k,α)` is `j ↦ decide (j ∈ ovars (argW (andGateIso k) α))`. -/
noncomputable def Aslot {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Lin.BMat ((andGateSet p).card * 2) n :=
  fun sl j => slotMatT p j sl

theorem Aslot_row_eq {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (k : Fin (andGateSet p).card) (alpha : Fin 2) :
    (fun j => Aslot p (finProdFinEquiv (k, alpha)) j)
      = fun j => decide (j ∈ ovars p (argW p ((andGateIso p k).1) alpha)) := by
  classical
  funext j
  unfold Aslot slotMatT
  rw [Equiv.symm_apply_apply]
  by_cases h : j ∈ ovars p (argW p ((andGateIso p k).1) alpha)
  · have hs : slotHas p j ⟨(andGateIso p k).1, alpha⟩ := ⟨andGateIso_and p k, h⟩
    rw [if_pos hs, decide_eq_true h]
  · have hs : ¬ slotHas p j ⟨(andGateIso p k).1, alpha⟩ := by intro hh; exact h hh.2
    rw [if_neg hs, decide_eq_false h]

/-- **`B` computes the slot matrix `A`** (when every `∧`-argument wire is nonempty): each of its rows
is the `Amat` row of the corresponding `∧`-argument wire, which `B` already represents. -/
theorem B_computes_Aslot {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (hne : ∀ (k : Fin (andGateSet p).card) (alpha : Fin 2),
      ovars p (argW p ((andGateIso p k).1) alpha) ≠ ∅) :
    Lin.Computes (B p) (Aslot p) := by
  intro sl
  obtain ⟨⟨k, alpha⟩, rfl⟩ := (finProdFinEquiv (m := (andGateSet p).card) (n := 2)).surjective sl
  set w := argW p ((andGateIso p k).1) alpha with hw
  have hand : (p.lines ((andGateIso p k).1)).op = GateOp.and := andGateIso_and p k
  have hwne := hne k alpha
  have hargw : w = arg0 p ((andGateIso p k).1) ∨ w = arg1 p ((andGateIso p k).1) := by
    fin_cases alpha
    · left; simp [hw, argW, arg0]
    · right; simp [hw, argW, arg1]
  have haw : w ∈ Arows p := (mem_Arows_iff p w).mpr ⟨⟨_, hargw, hand⟩, hwne⟩
  obtain ⟨i, hi⟩ := (rowEquiv p).surjective ⟨w, haw⟩
  obtain ⟨v, hv⟩ := B_repr_row p i
  refine ⟨v, ?_⟩
  rw [hv]
  funext j
  rw [Amat_apply]
  have hroww : rowWire p i = w := by simp only [rowWire, hi]
  rw [hroww]
  have heq := congrFun (Aslot_row_eq p k alpha) j
  rw [heq]

theorem linComplexity_le_B_of_computes {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    {A : Lin.BMat ((andGateSet p).card * 2) n} (hcomp : Lin.Computes (B p) A) :
    Lin.linComplexity A ≤ (B p).equivComplexity :=
  Nat.sInf_le ⟨B p, rfl, hcomp⟩

/-- **Cost of the slot matrix `A`.**  When every `∧`-argument wire is nonempty, the `{∨}`-subcircuit
`B` computes `Aᵀ = slotMatT` (same rows as `A = Aslot`), so `C⁺(A) = linComplexity (Aslot p)` is at
most the number of OR-gates. -/
theorem linComplexity_Aslot_le {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (hne : ∀ (k : Fin (andGateSet p).card) (alpha : Fin 2),
      ovars p (argW p ((andGateIso p k).1) alpha) ≠ ∅) :
    Lin.linComplexity (Aslot p) ≤ (orGates p).card :=
  (linComplexity_le_B_of_computes p (B_computes_Aslot p hne)).trans (B_equiv_le p)

/-- Cost plus `∧`-count bound: `C⁺(A) + L ≤ size` for the slot matrix `A = Aslot`. -/
theorem linComplexity_Aslot_add_andCard_le {n gc : ℕ}
    (p : Cslib.Circuits.Program signature n gc)
    (hne : ∀ (k : Fin (andGateSet p).card) (alpha : Fin 2),
      ovars p (argW p ((andGateIso p k).1) alpha) ≠ ∅) :
    Lin.linComplexity (Aslot p) + andCard p ≤ gc :=
  (Nat.add_le_add_right (linComplexity_Aslot_le p hne) (andCard p)).trans (orGates_andCard_le p)

open ThreshMon.Lin.Circuit.Counting

noncomputable def redSlots {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Finset (Fin ((andGateSet p).card * 2)) := by
  classical
  exact Finset.univ.filter (fun sl => ∃ j : Fin n, Aslot p sl j = true)

noncomputable def Ared {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Lin.BMat (redSlots p).card n :=
  fun c j => Aslot p ((redSlots p).orderIsoOfFin rfl c).1 j

theorem mem_redSlots {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (sl : Fin ((andGateSet p).card * 2)) :
    sl ∈ redSlots p ↔ ∃ j : Fin n, Aslot p sl j = true := by
  classical
  unfold redSlots
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem Aslot_row_nonempty {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (k : Fin (andGateSet p).card) (alpha : Fin 2) :
    (∃ j : Fin n, Aslot p (finProdFinEquiv (k, alpha)) j = true) ↔
      ovars p (argW p ((andGateIso p k).1) alpha) ≠ ∅ := by
  classical
  rw [ne_eq, Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro ⟨j, hj⟩
    have heq := congrFun (Aslot_row_eq p k alpha) j
    rw [hj] at heq
    have hmem : j ∈ ovars p (argW p ((andGateIso p k).1) alpha) := by
      by_contra hc
      rw [decide_eq_false hc] at heq
      exact absurd heq (by simp)
    exact fun hcon => hcon j hmem
  · intro hne
    push Not at hne
    obtain ⟨j, hj⟩ := hne
    refine ⟨j, ?_⟩
    have heq := congrFun (Aslot_row_eq p k alpha) j
    rw [heq, decide_eq_true hj]

/-- **`B` computes the reduced slot matrix `Ared`** (paper part iii), with no nonempty-argument
assumption: a zero `∧`-slot row of `Aslot` is simply dropped. -/
theorem B_computes_Ared {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Lin.Computes (B p) (Ared p) := by
  intro c
  -- the underlying slot index sl
  set sl := (redSlots p).orderIsoOfFin rfl c
  have hslmem : sl.1 ∈ redSlots p := sl.2
  rw [mem_redSlots] at hslmem
  obtain ⟨j0, hj0⟩ := hslmem
  -- sl = finProdFinEquiv (k, alpha)
  obtain ⟨⟨k, alpha⟩, hk⟩ := (finProdFinEquiv (m := (andGateSet p).card) (n := 2)).surjective sl.1
  have hne : ovars p (argW p ((andGateIso p k).1) alpha) ≠ ∅ := by
    rw [← Aslot_row_nonempty p k alpha]
    exact ⟨j0, by rw [hk]; exact hj0⟩
  -- reuse B_computes_Aslot's row, but for the specific slot
  set w := argW p ((andGateIso p k).1) alpha with hw
  have hand : (p.lines ((andGateIso p k).1)).op = GateOp.and := andGateIso_and p k
  have hargw : w = arg0 p ((andGateIso p k).1) ∨ w = arg1 p ((andGateIso p k).1) := by
    fin_cases alpha
    · left; simp [hw, argW, arg0]
    · right; simp [hw, argW, arg1]
  have haw : w ∈ Arows p := (mem_Arows_iff p w).mpr ⟨⟨_, hargw, hand⟩, hne⟩
  obtain ⟨i, hi⟩ := (rowEquiv p).surjective ⟨w, haw⟩
  obtain ⟨v, hv⟩ := B_repr_row p i
  refine ⟨v, ?_⟩
  rw [hv]
  funext j
  rw [Amat_apply, Ared]
  have hroww : rowWire p i = w := by simp only [rowWire, hi]
  rw [hroww]
  have hsl : ((redSlots p).orderIsoOfFin rfl c).1 = (finProdFinEquiv (k, alpha) : Fin ((andGateSet p).card * 2)) := by
    rw [← hk]
  rw [hsl]
  rw [congrFun (Aslot_row_eq p k alpha) j, hw]

/-- **Cost of the reduced slot matrix (paper part iii).**  `C⁺(Ared) + L ≤ size`, with no
nonempty-argument assumption. -/
theorem linComplexity_Ared_add_andCard_le {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Lin.linComplexity (Ared p) + andCard p ≤ gc := by
  have hcomp := B_computes_Ared p
  have hle : Lin.linComplexity (Ared p) ≤ (B p).equivComplexity :=
    Nat.sInf_le ⟨B p, rfl, hcomp⟩
  calc Lin.linComplexity (Ared p) + andCard p
      ≤ (B p).equivComplexity + andCard p := Nat.add_le_add_right hle _
    _ ≤ gc := (Nat.add_le_add_right (B_equiv_le p) (andCard p)).trans (orGates_andCard_le p)

/-- **`Ared` has no zero row.** -/
theorem Ared_no_zero_row {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    ∀ i, ∃ j, Ared p i j = true := by
  intro i
  set c := i
  set sl := (redSlots p).orderIsoOfFin rfl c
  have hslmem : sl.1 ∈ redSlots p := sl.2
  rw [mem_redSlots] at hslmem
  obtain ⟨j, hj⟩ := hslmem
  exact ⟨j, hj⟩


/-- Column `j` of `Ared` (paper row `j` of `Aᵀ`) has the same cardinality as row `j` of `slotMatT`. -/
theorem col_Ared_card_slotMatT {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n) :
    (Finset.univ.filter (fun c : Fin (redSlots p).card => Ared p c j = true)).card
      = (Lin.rowSupport (slotMatT p) j).card := by
  classical
  have hmap : ∀ c ∈ (Finset.univ.filter (fun c : Fin (redSlots p).card => Ared p c j = true)),
      ((redSlots p).orderIsoOfFin rfl c).1 ∈ Lin.rowSupport (slotMatT p) j := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [Lin.mem_rowSupport]
    unfold Ared Aslot at hc
    exact hc.2
  have hinj : Set.InjOn (fun c : Fin (redSlots p).card => ((redSlots p).orderIsoOfFin rfl c).1)
      ↑(Finset.univ.filter (fun c => Ared p c j = true)) := by
    intro a _ b _ h
    exact (redSlots p).orderIsoOfFin rfl |>.injective (Subtype.ext h)
  have himg : (Finset.univ.filter (fun c : Fin (redSlots p).card => Ared p c j = true)).image
      (fun c => ((redSlots p).orderIsoOfFin rfl c).1) = Lin.rowSupport (slotMatT p) j := by
    ext sl
    constructor
    · intro h; rw [Finset.mem_image] at h; obtain ⟨c, hc, rfl⟩ := h; exact hmap c hc
    · intro hsl
      rw [Lin.mem_rowSupport] at hsl
      have hslmem : sl ∈ redSlots p := (mem_redSlots p sl).mpr ⟨j, hsl⟩
      refine Finset.mem_image.mpr ⟨(redSlots p).orderIsoOfFin rfl |>.symm ⟨sl, hslmem⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold Ared; rw [OrderIso.apply_symm_apply]; exact hsl
      · exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)
  rw [← himg, Finset.card_image_of_injOn hinj]


theorem redMatT_rowSupport {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n) :
    Lin.rowSupport (fun j c => Ared p c j) j
      = Finset.univ.filter (fun c : Fin (redSlots p).card => Ared p c j = true) := by
  rfl

theorem card_rowSupport_slotMatT' {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n) :
    (Lin.rowSupport (slotMatT p) j).card = (slotOcc p j).card := by
  classical
  rcases Nat.eq_zero_or_pos (andGateSet p).card with h0 | hpos
  · have hus : Lin.rowSupport (slotMatT p) j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro sl hsl
      rw [Lin.mem_rowSupport] at hsl
      have hc0 : (andGateSet p).card * 2 = 0 := by rw [h0]
      exact absurd sl.2 (by simp [hc0])
    have hso : slotOcc p j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      rw [mem_slotOcc] at hs
      have h0' : (andGateSet p) = ∅ := Finset.card_eq_zero.mp h0
      rw [andGateSet, Finset.eq_empty_iff_forall_notMem] at h0'
      exact h0' s.1 (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hs.1⟩)
    rw [hus, hso, Finset.card_empty, Finset.card_empty]
  · exact card_rowSupport_slotMatT p hpos j

theorem lightRows_AredT_eq {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    Lin.Circuit.lightRows (fun j c => Ared p c j) = unitVars p := by
  classical
  ext j
  rw [Lin.Circuit.mem_lightRows, redMatT_rowSupport, col_Ared_card_slotMatT p j,
      card_rowSupport_slotMatT' p j, unitVars_eq_weight_one]

end Extract
end ThreshMon

set_option linter.unusedVariables false

/-!
# Paper-faithful refined counting for Lemma 1

Section 3's **second assertion** of Lemma 1 derives the refined count

  `#{heavy rows} ≤ C(|B1|, 2) + r·|B1| + p`

from the matrix's *actual* parameters `p` (number of weight-`2` rows) and `r` (the greatest number of
rows of the form `σ ∨ e₁, …, σ ∨ e_r`, `σ` a fixed heavy row of weight `≥ 1`, `e_i` weight-`1`
rows).  

The argument is the paper's type-split of the operand supports of the heavy rows:

* `bothB1` rows — both operands have weight `≥ 2` — inject (via the operand pair) into the
  `2`-subsets of `B1`, giving `≤ C(|B1|, 2)` (`bothB1_piece`);
* `oneB1` rows — exactly one operand has weight `≥ 2` and the other has weight `1` — have
  `rowSupport = insert c σ` with `σ ∈ B1`, `c ∉ σ` (the paper's family `σ ∨ e`), so they inject into
  `Σ_{σ ∈ B1} famRows σ`, whose cardinality is `≤ r·|B1|` (`oneB1_card_le_sum`);
* `bothB0` rows — both operands have weight `1` — are exactly the weight-`2` rows
  (`bothB0_subset_wt2`), giving `≤ p`.

Their cardinalities sum to `#heavy` (`heavy_card_sum`), yielding `heavy_count_paper`.  These are
proved for binary `{∨}`-circuits (`C.IsBinary`), matching the `refined_lemma1_binary` interface.
-/
open Cslib.Circuits

namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting
variable {nc nr : ℕ}

/-- Rows of weight exactly two. -/
def wt2 (A : BMat nr nc) : Finset (Fin nr) := Finset.univ.filter (fun i => (rowSupport A i).card = 2)
@[simp] theorem mem_wt2 (A : BMat nr nc) (i : Fin nr) : i ∈ wt2 A ↔ (rowSupport A i).card = 2 := by
  simp [wt2]

/-- The "both operands have weight ≥ 2" class. -/
noncomputable def bothB1 {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) : Finset (Fin nr) :=
  (heavyRows A).filter (fun i => 2 ≤ (opL (A := A) hbin hρ i).card ∧ 2 ≤ (opR (A := A) hbin hρ i).card)

/-- The "exactly one operand has weight ≥ 2" class. -/
noncomputable def oneB1 {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) : Finset (Fin nr) :=
  (heavyRows A).filter (fun i =>
    (2 ≤ (opL (A := A) hbin hρ i).card ∧ (opR (A := A) hbin hρ i).card = 1) ∨
    (2 ≤ (opR (A := A) hbin hρ i).card ∧ (opL (A := A) hbin hρ i).card = 1))

/-- The "both operands have weight 1" class: exactly the weight-2 rows. -/
noncomputable def bothB0 {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) : Finset (Fin nr) :=
  (heavyRows A).filter (fun i => (opL (A := A) hbin hρ i).card = 1 ∧ (opR (A := A) hbin hρ i).card = 1)

end Counting
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting
variable {nc nr : ℕ}

theorem bothB0_subset_wt2 {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    bothB0 (A := A) hbin hρ ⊆ wt2 A := by
  intro i hi
  rw [bothB0, Finset.mem_filter] at hi
  obtain ⟨hheavy, hL1, hR1⟩ := hi
  have h2 : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp hheavy
  obtain ⟨aL, hLeq⟩ := Finset.card_eq_one.mp hL1
  obtain ⟨aR, hReq⟩ := Finset.card_eq_one.mp hR1
  have hone : rowSupport A i = opL (A := A) hbin hρ i ∪ opR (A := A) hbin hρ i :=
    (op_union hbin hρ h2).symm
  have hne : aL ≠ aR := by
    intro h; apply op_ne hbin hρ h2
    rw [hLeq, hReq, h]
  rw [mem_wt2, hone, hLeq, hReq]
  rw [Finset.card_eq_two]; exact ⟨aL, aR, hne, rfl⟩

theorem bothB1_piece {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    (bothB1 (A := A) hbin hρ).card ≤ (B1 hbin hρ).card.choose 2 := by
  classical
  have hmap : ∀ i ∈ bothB1 (A := A) hbin hρ,
      opPairF hbin hρ i ∈ (B1 hbin hρ).powersetCard 2 := by
    intro i hi
    rw [bothB1, Finset.mem_filter] at hi
    obtain ⟨hheavy, hL2, hR2⟩ := hi
    have h2 : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp hheavy
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [opPairF, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact opL_mem_B1 hbin hρ h2 hL2
      · exact opR_mem_B1 hbin hρ h2 hR2
    · rw [opPairF, Finset.card_pair (op_ne hbin hρ h2)]
  have hinj : Set.InjOn (opPairF hbin hρ) ↑(bothB1 (A := A) hbin hρ) :=
    fun a ha b hb he => opPairF_injOn hinc hbin hρ (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
      (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1 he
  have := Finset.card_le_card_of_injOn (opPairF hbin hρ) (by
    intro x hx; exact hmap x (by simpa using hx)) hinj
  rwa [Finset.card_powersetCard] at this

end Counting
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting
variable {nc nr : ℕ}

/-- In a class-2 row (one operand weight ≥ 2, the other weight 1) the weight-≥2 operand `σ` and the
weight-1 operand `{c}` satisfy `rowSupport i = insert c σ` with `c ∉ σ`. -/
theorem oneB1_rowSupport_form {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) {i : Fin nr}
    (hheavy : i ∈ heavyRows A)
    (hcase : (2 ≤ (opL (A := A) hbin hρ i).card ∧ (opR (A := A) hbin hρ i).card = 1) ∨
             (2 ≤ (opR (A := A) hbin hρ i).card ∧ (opL (A := A) hbin hρ i).card = 1)) :
    ∃ σ : Finset (Fin nc), σ ∈ B1 hbin hρ ∧ ∃ c : Fin nc, c ∉ σ ∧ rowSupport A i = insert c σ := by
  have h2 : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp hheavy
  rcases hcase with ⟨hL2, hR1⟩ | ⟨hR2, hL1⟩
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hR1
    have hcnot : c ∉ opL (A := A) hbin hρ i := by
      intro hmem
      have hsub : opR (A := A) hbin hρ i ⊆ opL (A := A) hbin hρ i := by
        rw [hc]; exact Finset.singleton_subset_iff.mpr hmem
      have hunion : opL (A := A) hbin hρ i ∪ opR (A := A) hbin hρ i = opL (A := A) hbin hρ i :=
        Finset.union_eq_left.mpr hsub
      have hrow : rowSupport A i = opL (A := A) hbin hρ i := by
        rw [← op_union hbin hρ h2, hunion]
      have hss := opL_ssubset hbin hρ h2
      rw [hrow] at hss; exact hss.ne rfl
    refine ⟨opL (A := A) hbin hρ i, opL_mem_B1 hbin hρ h2 hL2, c, hcnot, ?_⟩
    show rowSupport A i = insert c (opL (A := A) hbin hρ i)
    rw [← op_union (A := A) hbin hρ h2, hc]
    rw [Finset.union_comm, Finset.insert_eq]
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hL1
    have hcnot : c ∉ opR (A := A) hbin hρ i := by
      intro hmem
      have hsub : opL (A := A) hbin hρ i ⊆ opR (A := A) hbin hρ i := by
        rw [hc]; exact Finset.singleton_subset_iff.mpr hmem
      have hunion : opL (A := A) hbin hρ i ∪ opR (A := A) hbin hρ i = opR (A := A) hbin hρ i :=
        Finset.union_eq_right.mpr hsub
      have hrow : rowSupport A i = opR (A := A) hbin hρ i := by
        rw [← op_union hbin hρ h2, hunion]
      have hss := opR_ssubset hbin hρ h2
      rw [hrow] at hss; exact hss.ne rfl
    refine ⟨opR (A := A) hbin hρ i, opR_mem_B1 hbin hρ h2 hR2, c, hcnot, ?_⟩
    show rowSupport A i = insert c (opR (A := A) hbin hρ i)
    rw [← op_union (A := A) hbin hρ h2, hc, Finset.insert_eq]

end Counting
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting
variable {nc nr : ℕ}

/-- Every class-2 row maps to *some* `σ ∈ B1` with `rowSupport i ∈ famRows σ`; and the map is
well-defined through the chosen `σ` (its class-2 operand). We bound the class-2 count by
`Σ_{σ ∈ B1} (famRows σ).card` via an injection into the sigma type. -/
theorem oneB1_card_le_sum {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    (oneB1 (A := A) hbin hρ).card ≤ ∑ σ ∈ B1 hbin hρ, (famRows A σ).card := by
  classical
  choose! sg hsg using fun i (hi : i ∈ oneB1 (A := A) hbin hρ) => by
    rw [oneB1, Finset.mem_filter] at hi
    exact oneB1_rowSupport_form hbin hρ hi.1 hi.2
  have hfib : ∀ σ ∈ B1 hbin hρ,
      ((oneB1 (A := A) hbin hρ).filter (fun i => sg i = σ)).card ≤ (famRows A σ).card := by
    intro σ hσ
    have hmaps : ∀ i ∈ (oneB1 (A := A) hbin hρ).filter (fun i => sg i = σ),
        i ∈ famRows A σ := by
      intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨hione, hsg_eq⟩ := hi
      rw [mem_famRows, ← hsg_eq]
      exact (hsg i hione).2
    exact Finset.card_le_card_of_injOn (fun i => i)
      (by intro i hi; exact hmaps i hi)
      (fun a _ b _ h => h)
  have hsplit : (oneB1 (A := A) hbin hρ).card
      = ∑ σ ∈ B1 hbin hρ, ((oneB1 (A := A) hbin hρ).filter (fun i => sg i = σ)).card :=
    Finset.card_eq_sum_card_fiberwise (f := sg) (s := oneB1 (A := A) hbin hρ) (t := B1 hbin hρ)
      (by intro i hi; exact (hsg i (Finset.mem_coe.mp hi)).1)
  rw [hsplit]
  exact Finset.sum_le_sum hfib

end Counting
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting
variable {nc nr : ℕ}

/-- The three classes partition the heavy rows. -/
theorem heavy_partition {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    heavyRows A = bothB1 (A := A) hbin hρ ∪ oneB1 (A := A) hbin hρ ∪ bothB0 (A := A) hbin hρ := by
  classical
  ext i
  simp only [bothB1, oneB1, bothB0, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hi
    have h2 : 2 ≤ (rowSupport A i).card := (mem_heavyRows A i).mp hi
    have hLpos : 1 ≤ (opL (A := A) hbin hρ i).card := Finset.card_pos.mpr (opL_nonempty hbin hρ h2)
    have hRpos : 1 ≤ (opR (A := A) hbin hρ i).card := Finset.card_pos.mpr (opR_nonempty hbin hρ h2)
    by_cases hL2 : 2 ≤ (opL (A := A) hbin hρ i).card
    · by_cases hR2 : 2 ≤ (opR (A := A) hbin hρ i).card
      · exact Or.inl (Or.inl ⟨hi, hL2, hR2⟩)
      · exact Or.inl (Or.inr ⟨hi, Or.inl ⟨hL2, by omega⟩⟩)
    · have hL1 : (opL (A := A) hbin hρ i).card = 1 := by omega
      by_cases hR2 : 2 ≤ (opR (A := A) hbin hρ i).card
      · exact Or.inl (Or.inr ⟨hi, Or.inr ⟨hR2, hL1⟩⟩)
      · exact Or.inr ⟨hi, hL1, by omega⟩
  · rintro ((⟨hi, _, _⟩ | ⟨hi, _⟩) | ⟨hi, _, _⟩) <;> exact hi

theorem disjoint_bothB1_oneB1 {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    Disjoint (bothB1 (A := A) hbin hρ) (oneB1 (A := A) hbin hρ) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [bothB1, Finset.mem_filter] at h1
  rw [oneB1, Finset.mem_filter] at h2
  obtain ⟨_, hL2, hR2⟩ := h1
  rcases h2.2 with ⟨_, hR1⟩ | ⟨_, hL1⟩ <;> omega

theorem disjoint_bothB1_bothB0 {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    Disjoint (bothB1 (A := A) hbin hρ) (bothB0 (A := A) hbin hρ) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [bothB1, Finset.mem_filter] at h1
  rw [bothB0, Finset.mem_filter] at h2
  obtain ⟨_, hL2, _⟩ := h1
  obtain ⟨_, hL1, _⟩ := h2
  omega

theorem disjoint_oneB1_bothB0 {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    Disjoint (oneB1 (A := A) hbin hρ) (bothB0 (A := A) hbin hρ) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [oneB1, Finset.mem_filter] at h1
  rw [bothB0, Finset.mem_filter] at h2
  obtain ⟨_, hL1, _⟩ := h2
  rcases h1.2 with ⟨hL2, _⟩ | ⟨hR2, _⟩ <;> omega

theorem heavy_card_sum {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    (heavyRows A).card = (bothB1 (A := A) hbin hρ).card + (oneB1 (A := A) hbin hρ).card
      + (bothB0 (A := A) hbin hρ).card := by
  conv_lhs => rw [heavy_partition hbin hρ]
  have d' : Disjoint (bothB1 (A := A) hbin hρ ∪ oneB1 (A := A) hbin hρ) (bothB0 (A := A) hbin hρ) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_bothB1_bothB0 hbin hρ, disjoint_oneB1_bothB0 hbin hρ⟩
  rw [Finset.card_union_of_disjoint d',
      Finset.card_union_of_disjoint (disjoint_bothB1_oneB1 hbin hρ)]

end Counting
end Circuit
end Lin
end ThreshMon

namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting
variable {nc nr : ℕ}

/-- **The paper-faithful refined count.**  If `r` bounds `|famRows σ|` for every `σ ∈ B1` and `p` bounds
the number of weight-2 rows (`bothB0`), then
`H ≤ C(|B1|,2) + r·|B1| + p`. -/
theorem heavy_count_paper {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    (r p : ℕ)
    (hr : ∀ σ ∈ B1 hbin hρ, (famRows A σ).card ≤ r)
    (hp : (bothB0 (A := A) hbin hρ).card ≤ p) :
    (heavyRows A).card ≤ (B1 hbin hρ).card.choose 2 + r * (B1 hbin hρ).card + p := by
  rw [heavy_card_sum hbin hρ]
  have h1 := bothB1_piece hinc hbin hρ
  have h2 := oneB1_card_le_sum hbin hρ
  have h2' : (oneB1 (A := A) hbin hρ).card ≤ r * (B1 hbin hρ).card := by
    refine h2.trans ?_
    have hsum : ∑ σ ∈ B1 hbin hρ, (famRows A σ).card ≤ ∑ _σ ∈ B1 hbin hρ, r :=
      Finset.sum_le_sum hr
    rw [Finset.sum_const, smul_eq_mul] at hsum
    rw [Nat.mul_comm]; exact hsum
  nlinarith [h1, h2', hp]

end Counting
end Circuit
end Lin
end ThreshMon


namespace ThreshMon
namespace Lin
namespace Circuit
open MatrixFacts
namespace Counting
variable {nc nr : ℕ}

/-- **`bothB0` is exactly the set of weight-`2` rows** (the paper's `p`). -/
theorem bothB0_eq_wt2 {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i) :
    bothB0 (A := A) hbin hρ = wt2 A := by
  classical
  apply Finset.Subset.antisymm (bothB0_subset_wt2 hbin hρ)
  intro i hi
  rw [mem_wt2] at hi
  have h2 : 2 ≤ (rowSupport A i).card := by omega
  rw [bothB0, Finset.mem_filter]
  refine ⟨by rw [mem_heavyRows]; omega, ?_, ?_⟩
  · have hlt : (opL (A := A) hbin hρ i).card < (rowSupport A i).card :=
      Finset.card_lt_card (opL_ssubset hbin hρ h2)
    have hpos : 1 ≤ (opL (A := A) hbin hρ i).card :=
      Finset.card_pos.mpr (opL_nonempty hbin hρ h2)
    omega
  · have hlt : (opR (A := A) hbin hρ i).card < (rowSupport A i).card :=
      Finset.card_lt_card (opR_ssubset hbin hρ h2)
    have hpos : 1 ≤ (opR (A := A) hbin hρ i).card :=
      Finset.card_pos.mpr (opR_nonempty hbin hρ h2)
    omega

end Counting
end Circuit
end Lin

open Cslib.Circuits
namespace Lin
namespace Circuit
open MatrixFacts
variable {nc nr : ℕ}

/-- **Paper-faithful refined Lemma 1.**  The second assertion of Lemma 1, with the refined counting
inequality `H ≤ C(|B1|,2) + r·|B1| + p` **derived** from the paper's actual parameters `r` (a bound on
every family `famRows σ`, `σ ∈ B1`) and `p` (a bound on the weight-`2` rows), rather than assumed.

Statement: for a binary `{∨}`-circuit `C` computing a Boolean matrix `A` with pairwise incomparable
rows, no zero columns, and `nr` rows / `nc` columns, the refined bound
`(nr − r − q) + √(2(nr − p − q) + (r − 1/2)²) + 1/2 ≤ C.complexity` holds, where `q = #weight-1 rows`
of `A`. -/
theorem refined_lemma1_paper {A : BMat nr nc} {C : Circuit nc} {ρ : Fin nr → Fin C.N}
    (hinc : RowsIncomparable A) (hbin : C.IsBinary) (hρ : ∀ i, C.repr (ρ i) = A i)
    (q p r : ℕ) (hq : q = (lightRows A).card) (hpq : p ≤ nr - q) (hr1 : 1 ≤ r) (hrq : r + q ≤ nr)
    (hnr2 : 2 ≤ nr)
    (hr : ∀ σ ∈ Counting.B1 hbin hρ, (Counting.famRows A σ).card ≤ r)
    (hp : (Counting.wt2 A).card ≤ p) :
    ((nr - r - q : ℕ) : ℝ) + Real.sqrt (2 * ((nr - p - q : ℕ):ℝ) + ((r:ℝ) - 1/2)^2) + 1/2
      ≤ (C.complexity : ℝ) := by
  refine Counting.refined_lemma1_binary hinc hbin hρ q p r hq hpq hr1 hrq hnr2 ?_
  have hb0 : (Counting.bothB0 (A := A) hbin hρ).card ≤ p := by
    rw [Counting.bothB0_eq_wt2 hbin hρ]; exact hp
  exact Counting.heavy_count_paper hinc hbin hρ r p hr hb0

end Circuit
end Lin



open Cslib.Circuits
namespace Lin
namespace Circuit
open MatrixFacts
variable {nc nr : ℕ}

/-- **Refined Lemma 1 (matrix form, paper-faithful).**  Packaging `refined_lemma1_paper` through the
minimal binary `{∨}`-circuit.  Unlike `refined_lemma1`, the refined counting inequality is **derived**
from the paper's parameters `r` (a bound on every family `famRows σ`) and `p` (a bound on the weight-`2`
rows) of the matrix `A` itself, instead of being an opaque hypothesis. -/
theorem refined_lemma1_paper_mat {A : BMat nr nc} (hinc : RowsIncomparable A)
    (hcol : ∀ j : Fin nc, ∃ i : Fin nr, A i j = true)
    (hnr2 : 2 ≤ nr) (q p r : ℕ)
    (hq : q = (lightRows A).card) (hpq : p ≤ nr - q) (hr1 : 1 ≤ r) (hrq : r + q ≤ nr)
    (C0 : Circuit nc) (hC0 : C0.equivComplexity = linComplexity A) (h0comp : Computes C0 A)
    (hr : ∀ (ρ : Fin nr → Fin (C0.binar).N) (hρ : ∀ i, (C0.binar).repr (ρ i) = A i)
            (σ : Finset (Fin nc)), σ ∈ Counting.B1 (binar_isBinary C0) hρ → (Counting.famRows A σ).card ≤ r)
    (hp : (Counting.wt2 A).card ≤ p) :
    ((nr - r - q : ℕ) : ℝ) + Real.sqrt (2 * ((nr - p - q : ℕ):ℝ) + ((r:ℝ) - 1/2)^2) + 1/2
      ≤ (linComplexity A : ℝ) := by
  classical
  have hbinc : Computes (C0.binar) A := binar_computes C0 A h0comp
  obtain ⟨ρ, hρ⟩ := exists_repr_of_computes (C0.binar) A hbinc
  have hbinb := refined_lemma1_paper hinc (binar_isBinary C0) hρ q p r hq hpq hr1 hrq hnr2 (hr ρ hρ) hp
  rw [binar_complexity] at hbinb
  rw [← hC0]
  exact hbinb

end Circuit
end Lin



open Cslib.Circuits
namespace Lin
namespace Circuit
open MatrixFacts
variable {nc nr : ℕ}

/-- **Paper-faithful `hrefined` endgame.**  From the paper's paragraph-(iv)/(v) data on `A` (the
matrix `Aᵀ` of `∧`-argument sums): `q ≤ 1` (weight-`1` rows), `p ≤ 2L − q` (weight-`2` rows),
`r ≤ L` (family bound), and the *derived* refined count (hence the paper-faithful Lemma 1), we obtain
the `hrefined` numeric bound `(n − L − 1) + √(2(n − 2L) + (L−½)²) + ½ ≤ C⁺(A)`. -/
theorem refined_endgame_paper {A : BMat nr nc} (hinc : RowsIncomparable A)
    (hcol : ∀ j : Fin nc, ∃ i : Fin nr, A i j = true)
    (hnr2 : 2 ≤ nr) (hnr : nc < nr)
    (L q p r : ℕ) (h2L : nc ≤ 2 * L) (hLt : 2 * L < nr)
    (hq1 : q ≤ 1) (hr1 : 1 ≤ r) (hrL : r ≤ L) (hpq : p ≤ 2 * L - q)
    (hq : q = (lightRows A).card)
    (hpq' : p ≤ nr - q) (hrq : r + q ≤ nr)
    (C0 : Circuit nc) (hC0 : C0.equivComplexity = linComplexity A) (h0comp : Computes C0 A)
    (hr : ∀ (ρ : Fin nr → Fin (C0.binar).N) (hρ : ∀ i, (C0.binar).repr (ρ i) = A i)
            (σ : Finset (Fin nc)), σ ∈ Counting.B1 (binar_isBinary C0) hρ → (Counting.famRows A σ).card ≤ r)
    (hp : (Counting.wt2 A).card ≤ p) :
    ((nr - L - 1 : ℕ) : ℝ) + Real.sqrt (2 * ((nr - 2*L : ℕ):ℝ) + ((L:ℝ) - 1/2)^2) + 1/2
      ≤ (linComplexity A : ℝ) := by
  have hq_le_n : q ≤ nr := by omega
  have hlow := refined_lemma1_paper_mat hinc hcol hnr2 q p r hq hpq' hr1 hrq C0 hC0 h0comp hr hp
  have hbridge := refined_ge_target nr L q p r hnr2 hLt hq1 hr1 hrL hpq hq_le_n hpq' hrq
  linarith [hlow, hbridge]

end Circuit
end Lin

open Cslib.Circuits

/-- **Matrix arm from the paper's slot-matrix data.**  Faithful replacement for the opaque
`hmat_of_hrefined`.  Given the slot matrix `A` (the paper's `Aᵀ`, rows = variables) of a `T_n^2`
circuit with `2L < n`, whose linear complexity plus the `L` AND-gates fits in `c.size` (paper part
(iii)), together with the paper's paragraph-(iv)/(v) data

* `q ≤ 1` (part iv), `p ≤ 2L − q`, `r ≤ L` (part v), and
* the refined count `Σ_{σ ∈ B1} famRows σ ≤ r·|B1|`, `wt2 A ≤ p` on a minimal `{∨}`-circuit `C0`
  (Lemma 1's second assertion, now *proved* in `RefinedCount.heavy_count_paper`),

we obtain the paragraph-(ii)/(vi) matrix arm
`2n − 2L − ½ + √(2(n − 2L) + (L − ½)²) ≤ c.size` (for `2L < n`). -/
theorem hmat_of_slotdata (n : ℕ) (hn : 2 ≤ n) (c : Circuit n 1)
    (hc : c.Computes interp (single (threshold n 2)))
    (hLt : circuitOpCount isAnd c * 2 < n)
    (mm : ℕ) (A : Lin.BMat mm n)
    (hmm : mm ≤ 2 * circuitOpCount isAnd c)
    (hrow : ∀ i, ∃ j, A i j = true) (hcol : ∀ j, ∃ i, A i j = true)
    (hinc : Lin.RowsIncomparable (fun j i => A i j))
    (hcost : Lin.linComplexity A + circuitOpCount isAnd c ≤ c.size)
    (q p r : ℕ) (hq1 : q ≤ 1) (hpq : p ≤ 2 * circuitOpCount isAnd c - q) (hrL : r ≤ circuitOpCount isAnd c)
    (hr1 : 1 ≤ r) (hq : q = (Lin.Circuit.lightRows (fun j i => A i j)).card)
    (hpq' : p ≤ n - q) (hrq : r + q ≤ n)
    (C0 : Lin.Circuit mm) (hC0 : C0.equivComplexity = Lin.linComplexity (fun j i => A i j))
    (h0comp : Lin.Computes C0 (fun j i => A i j))
    (hr : ∀ (ρ : Fin n → Fin (C0.binar).N) (hρ : ∀ i, (C0.binar).repr (ρ i) = (fun j i => A i j) i)
            (σ : Finset (Fin mm)), σ ∈ Lin.Circuit.Counting.B1 (Lin.Circuit.binar_isBinary C0) hρ →
            (Lin.Circuit.Counting.famRows (fun j i => A i j) σ).card ≤ r)
    (hp : (Lin.Circuit.Counting.wt2 (fun j i => A i j)).card ≤ p) :
    2*(n:ℝ) - 2*(circuitOpCount isAnd c:ℝ) - 1/2
      + Real.sqrt (2*((n:ℝ) - 2*(circuitOpCount isAnd c:ℝ))
          + ((circuitOpCount isAnd c:ℝ) - 1/2)^2) ≤ (c.size:ℝ) := by
  set L := circuitOpCount isAnd c with hL
  have hmmn : mm < n := by omega
  have h2L : mm ≤ 2 * L := hmm
  have hLt' : 2 * L < n := by omega
  have href : ((n - L - 1 : ℕ) : ℝ)
      + Real.sqrt (2 * ((n - 2*L : ℕ):ℝ) + ((L:ℝ) - 1/2)^2) + 1/2
      ≤ (Lin.linComplexity (fun j i => A i j) : ℝ) :=
    Lin.Circuit.refined_endgame_paper hinc hrow hn (by omega) L q p r h2L hLt' hq1 hr1 hrL hpq
      hq hpq' hrq C0 hC0 h0comp hr hp
  have htrans := Lin.transpose_principle A hrow hcol
  have hCA : (Lin.linComplexity A : ℝ) = (Lin.linComplexity (fun j i => A i j) : ℝ) + (n:ℝ) - (mm:ℝ) := by
    have : (Lin.linComplexity (fun j i => A i j) : ℝ) + (n:ℝ) = (Lin.linComplexity A : ℝ) + (mm:ℝ) := by
      exact_mod_cast htrans
    linarith
  have hcostR : (Lin.linComplexity A : ℝ) + (L:ℝ) ≤ (c.size:ℝ) := by
    rw [hL]; exact_mod_cast hcost
  have hmmR : (mm:ℝ) ≤ 2*(L:ℝ) := by exact_mod_cast hmm
  have hargcast : ((n - 2*L : ℕ):ℝ) = (n:ℝ) - 2*(L:ℝ) := by
    rw [Nat.cast_sub (by omega : 2*L ≤ n)]; push_cast; ring
  have hargcast2 : ((n - L - 1 : ℕ):ℝ) = (n:ℝ) - (L:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - L), Nat.cast_sub (by omega : L ≤ n)]; push_cast; ring
  rw [hargcast, hargcast2] at href
  rw [hCA] at hcostR
  nlinarith [href, hcostR, hmmR]

end ThreshMon

namespace ThreshMon
namespace Extract
open ThreshMon.Lin

theorem wt2_AredT_eq {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    (ThreshMon.Lin.Circuit.Counting.wt2 (fun j c => Ared p c j)) =
      Finset.univ.filter (fun j : Fin n => (slotOcc p j).card = 2) := by
  classical
  ext j
  simp only [ThreshMon.Lin.Circuit.Counting.wt2, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show ThreshMon.Lin.rowSupport (fun j c => Ared p c j) j
        = Finset.univ.filter (fun c : Fin (redSlots p).card => Ared p c j = true) from rfl]
  rw [col_Ared_card_slotMatT p j, card_rowSupport_slotMatT' p j]

end Extract
end ThreshMon

namespace ThreshMon
namespace Extract
open ThreshMon.Lin ThreshMon.Lin.Circuit.Counting

noncomputable def underKA {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (c : Fin (redSlots p).card) : Fin (andGateSet p).card × Fin 2 :=
  (finProdFinEquiv (m := (andGateSet p).card) (n := 2)).symm ((redSlots p).orderIsoOfFin rfl c).1
noncomputable def under {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (c : Fin (redSlots p).card) : Fin gc × Fin 2 :=
  ((andGateIso p (underKA p c).1).1, (underKA p c).2)
theorem under_inj {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) : Function.Injective (under p) := by
  intro a b hab
  have hKA : underKA p a = underKA p b := by
    have h1 : (andGateIso p (underKA p a).1) = (andGateIso p (underKA p b).1) := by
      apply Subtype.ext; exact (Prod.mk.inj hab).1
    have h2 : (underKA p a).2 = (underKA p b).2 := (Prod.mk.inj hab).2
    have h3 : (underKA p a).1 = (underKA p b).1 := (andGateIso p).injective h1
    exact Prod.ext h3 h2
  have e1 : finProdFinEquiv (underKA p a) = ((redSlots p).orderIsoOfFin rfl a).1 := Equiv.apply_symm_apply _ _
  have e2 : finProdFinEquiv (underKA p b) = ((redSlots p).orderIsoOfFin rfl b).1 := Equiv.apply_symm_apply _ _
  have h2 : ((redSlots p).orderIsoOfFin rfl a).1 = ((redSlots p).orderIsoOfFin rfl b).1 := by rw [← e1, ← e2, hKA]
  exact (redSlots p).orderIsoOfFin rfl |>.injective (Subtype.ext h2)
theorem slotHas_under_iff {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (j : Fin n) (c : Fin (redSlots p).card) : Ared p c j = true ↔ slotHas p j (under p c) := by
  classical
  obtain ⟨ka, hka⟩ := (finProdFinEquiv (m := (andGateSet p).card) (n := 2)).surjective ((redSlots p).orderIsoOfFin rfl c).1
  obtain ⟨k, alpha⟩ := ka
  have hsl : ((redSlots p).orderIsoOfFin rfl c).1 = finProdFinEquiv (k, alpha) := hka.symm
  have hunder : under p c = ((andGateIso p k).1, alpha) := by unfold under underKA; rw [hsl]; simp only [Equiv.symm_apply_apply]
  have hAred : Ared p c j = slotMatT p j (finProdFinEquiv (k, alpha)) := by unfold Ared Aslot; rw [hsl]
  rw [hunder, hAred, slotMatT_true_iff]
theorem mem_slotOcc_under {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (j : Fin n) (c : Fin (redSlots p).card) : under p c ∈ slotOcc p j ↔ Ared p c j = true := by
  rw [mem_slotOcc, slotHas_under_iff]
noncomputable def toRedAux {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (k : Fin (andGateSet p).card) (alpha : Fin 2)
    (hmem : finProdFinEquiv (m := (andGateSet p).card) (n := 2) (k, alpha) ∈ redSlots p) :
    Fin (redSlots p).card := (redSlots p).orderIsoOfFin rfl |>.symm ⟨_, hmem⟩
theorem under_toRedAux {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (k : Fin (andGateSet p).card) (alpha : Fin 2)
    (hmem : finProdFinEquiv (m := (andGateSet p).card) (n := 2) (k, alpha) ∈ redSlots p) :
    under p (toRedAux p k alpha hmem) = ((andGateIso p k).1, alpha) := by
  unfold under underKA toRedAux; rw [OrderIso.apply_symm_apply]; simp only [Equiv.symm_apply_apply]

/-- Every slot in `slotOcc p j` has a red-index preimage under `under`. -/
theorem exists_red_of_mem_slotOcc {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    {j : Fin n} {s : Fin gc × Fin 2} (hs : s ∈ slotOcc p j) :
    ∃ c : Fin (redSlots p).card, under p c = s := by
  classical
  obtain ⟨g, alpha⟩ := s
  have hand : (p.lines g).op = GateOp.and := (mem_slotOcc p j (g, alpha)).mp hs |>.1
  let k : Fin (andGateSet p).card := (andGateIso p).symm ⟨g, by
    rw [andGateSet, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hand⟩⟩
  have hgk : (andGateIso p k).1 = g := by simp only [k]; rw [OrderIso.apply_symm_apply]
  have hnonzero : ∃ j', Aslot p (finProdFinEquiv (m := (andGateSet p).card) (n := 2) (k, alpha)) j' = true :=
    ⟨j, by rw [Aslot, slotMatT_true_iff, hgk]; exact (mem_slotOcc p j (g, alpha)).mp hs⟩
  have hmem : finProdFinEquiv (m := (andGateSet p).card) (n := 2) (k, alpha) ∈ redSlots p :=
    (mem_redSlots p _).mpr hnonzero
  exact ⟨toRedAux p k alpha hmem, by rw [under_toRedAux, hgk]⟩

/-- The red preimage of `slotOcc j` under `under` (a Finset of red indices). -/
noncomputable def redPre {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n) :
    Finset (Fin (redSlots p).card) := Finset.univ.filter (fun c => Ared p c j = true)

theorem redPre_image {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) (j : Fin n) :
    (redPre p j).image (under p) = slotOcc p j := by
  classical
  ext s
  simp only [Finset.mem_image, redPre, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact (mem_slotOcc_under p j c).mpr hc
  · intro hs
    obtain ⟨c, hc⟩ := exists_red_of_mem_slotOcc p hs
    refine ⟨c, ?_, hc⟩
    rw [slotHas_under_iff, hc]
    exact (mem_slotOcc p j s).mp hs

end Extract
end ThreshMon

namespace ThreshMon
namespace Extract
open ThreshMon.Lin ThreshMon.Lin.Circuit.Counting

/-- **`r ≤ L` transfer (paper part (v)).**  For any red-index family `σ`, the number of rows of
`Aredᵀ` of the form `σ ∨ e` is at most `L = #∧`-gates.  The family of `Aredᵀ` with common part `σ` is,
via the injective reindex `under`, exactly the paper's family `famMembers p (σ.image under)` in
`slotMat`; the paper's `famMembers_card_le_andCard_uncond` bounds it by `L`. -/
theorem famRows_AredT_card_le {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) (h3 : 3 ≤ n)
    (σ : Finset (Fin (redSlots p).card)) :
    (famRows (fun j c => Ared p c j) σ).card ≤ andCard p := by
  classical
  have heq : famRows (fun j c => Ared p c j) σ = famMembers p (σ.image (under p)) := by
    ext j
    rw [mem_famRows, mem_famMembers]
    constructor
    · rintro ⟨c, hc, hrow⟩
      have hrow' : redPre p j = insert c σ := hrow
      refine ⟨under p c, ?_, ?_⟩
      · intro hmem
        obtain ⟨c', hc', heq'⟩ := Finset.mem_image.mp hmem
        exact hc (under_inj p heq' ▸ hc')
      · rw [← redPre_image p j, hrow', Finset.image_insert]
    · rintro ⟨s, hs, hocc⟩
      obtain ⟨c, hc⟩ := exists_red_of_mem_slotOcc p (show s ∈ slotOcc p j from by rw [hocc]; exact Finset.mem_insert_self _ _)
      have hcnot : c ∉ σ := by
        intro hcin
        exact hs (Finset.mem_image.mpr ⟨c, hcin, hc⟩)
      refine ⟨c, hcnot, ?_⟩
      have himg : (redPre p j).image (under p) = (insert c σ).image (under p) := by
        rw [redPre_image p j, hocc, ← hc, Finset.image_insert]
      exact Finset.image_injective (under_inj p) himg
  rw [heq]
  exact famMembers_card_le_andCard_uncond p o hn hcomp h3 (σ.image (under p))

end Extract
end ThreshMon

namespace ThreshMon
namespace Extract
open ThreshMon.Lin ThreshMon.Lin.Circuit.Counting
open ThreshMon.Lin

theorem wt2_AredT_card_eq {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc) :
    (ThreshMon.Lin.Circuit.Counting.wt2 (fun j c => Ared p c j)).card
      = (ThreshMon.Lin.Circuit.Counting.weight2Rows (slotMat p)).card := by
  classical
  have h2 : (ThreshMon.Lin.Circuit.Counting.weight2Rows (slotMat p))
      = Finset.univ.filter (fun j : Fin n => (slotOcc p j).card = 2) := by
    ext j
    simp only [ThreshMon.Lin.Circuit.Counting.weight2Rows, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rowSupport_slotMat, Finset.card_map]
  rw [h2, ← wt2_AredT_eq]

theorem Ared_rows_incomparable {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) :
    RowsIncomparable (fun j c => Ared p c j) := by
  classical
  intro j j' hne hle
  have hle_goal : slotMat p j ≤ slotMat p j' := by
    intro sl
    by_cases hsj : slotMat p j sl = true
    · set s := (finProdFinEquiv (m := gc) (n := 2)).symm sl with hs
      have hsocc : s ∈ slotOcc p j := by
        rw [mem_slotOcc]; exact (slotMat_true_iff p j sl).mp hsj
      obtain ⟨c, hc⟩ := exists_red_of_mem_slotOcc p hsocc
      have hcj : Ared p c j = true := (slotHas_under_iff p j c).mpr (by rw [hc]; exact (mem_slotOcc p j s).mp hsocc)
      have hcj' : Ared p c j' = true := by
        have hcc := hle c
        simp only at hcc
        rw [hcj] at hcc
        cases hh : Ared p c j' with
        | true => rfl
        | false => rw [hh] at hcc; exact absurd hcc (by decide : ¬ (true ≤ false))
      have hsocc' : s ∈ slotOcc p j' := by rw [← hc]; rw [mem_slotOcc]; exact (slotHas_under_iff p j' c).mp hcj'
      rw [hsj, (show slotMat p j' sl = true from (slotMat_true_iff p j' sl).mpr (by rw [← hs]; exact (mem_slotOcc p j' s).mp hsocc'))]
    · rw [Bool.not_eq_true] at hsj; rw [hsj]; exact Bool.false_le _
  exact absurd hle_goal (slotMat_rows_incomparable p o hn hcomp j j' hne)

open ThreshMon.Lin ThreshMon.Lin.Circuit.Counting

/-- Every variable occurs in some `∧`-slot (column of `Ared` nonzero), from `Amat_no_zero_col`. -/
theorem Ared_no_zero_col {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (hn : 2 ≤ n) (hcomp : ∀ x, pval p o x = threshold n 2 x) :
    ∀ j, ∃ c, Ared p c j = true := by
  classical
  intro j
  obtain ⟨i, hi⟩ := Amat_no_zero_col p o hn hcomp j
  -- rowWire p i is an AND-arg wire with j in ovars; that wire = argW p m alpha for an AND gate m
  have hmem := rowWire_mem p i
  rw [mem_Arows_iff] at hmem
  obtain ⟨⟨m, ham, hand⟩, hne⟩ := hmem
  -- slot (m, alpha)
  have hAmat : Amat p i j = true := hi
  rw [Amat_apply] at hAmat
  have hmem2 : j ∈ ovars p (rowWire p i) := by
    by_contra hc; rw [decide_eq_false hc] at hAmat; exact absurd hAmat (by simp)
  -- alpha from ham
  obtain ⟨alpha, ha⟩ : ∃ alpha : Fin 2, argW p m alpha = rowWire p i := by
    rcases ham with h0 | h1
    · exact ⟨0, by rw [argW_zero]; exact h0.symm⟩
    · exact ⟨1, by rw [argW_one]; exact h1.symm⟩
  have hslot : slotHas p j (m, alpha) := by
    rw [slotHas, ha]; exact ⟨hand, hmem2⟩
  let k : Fin (andGateSet p).card := (andGateIso p).symm ⟨m, by rw [andGateSet, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hand⟩⟩
  have hgk : (andGateIso p k).1 = m := by simp only [k]; rw [OrderIso.apply_symm_apply]
  have hslot' : slotHas p j (m, alpha) := by rw [slotHas, ha]; exact ⟨hand, hmem2⟩
  have hnonzero : ∃ j', Aslot p (finProdFinEquiv (m := (andGateSet p).card) (n := 2) (k, alpha)) j' = true :=
    ⟨j, by
      rw [Aslot]
      exact (slotMatT_true_iff p j k alpha).mpr (by rw [hgk]; exact hslot')⟩
  have hred : finProdFinEquiv (m := (andGateSet p).card) (n := 2) (k, alpha) ∈ redSlots p :=
    (mem_redSlots p _).mpr hnonzero
  refine ⟨toRedAux p k alpha hred, ?_⟩
  rw [slotHas_under_iff, under_toRedAux, hgk]
  exact hslot

end Extract
end ThreshMon

namespace ThreshMon
namespace Extract

theorem size_zero_not_threshold2 (c : Circuit 2 1) (hsz : c.size = 0)
    (h : c.Computes interp (single (threshold 2 2))) : False := by
  have hpval : ∀ x, pval c.program (c.outputs 0) x = threshold 2 2 x := by
    intro x
    show c.eval interp x 0 = threshold 2 2 x
    have := h x; rw [this]; rfl
  -- generalize the output wire to Wire 2 0 by transporting along hsz
  -- pval only depends on the wire; with 0 gates the wire is an input
  have hgate : ∀ (g : Fin c.size), False := by
    intro g; rw [hsz] at g; exact Fin.elim0 g
  -- outputs 0 : Wire 2 c.size = Wire 2 0 (after hsz); obtain input index via elim
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, ∀ x, pval c.program (c.outputs 0) x = x i := by
    cases hh : c.outputs 0 with
    | input i => refine ⟨i, fun x => ?_⟩; simp [pval_input]
    | gate g => exact absurd (hgate g) (by simp)
  obtain ⟨x, hx1, hxw⟩ : ∃ x : Fin 2 → Bool, x i = true ∧ (Finset.univ.filter (fun k => x k = true)).card = 1 := by
    refine ⟨fun k => decide (k = i), by simp, ?_⟩
    rw [Finset.card_eq_one]; exact ⟨i, by ext k; simp [eq_comm]⟩
  have := hpval x
  rw [hi x] at this
  have hthr : threshold 2 2 x = false := by
    rw [threshold, decide_eq_false_iff_not]; show ¬ 2 ≤ weight x; rw [weight]; omega
  rw [hthr] at this
  exact absurd this (by rw [hx1]; simp)

end Extract
end ThreshMon

namespace ThreshMon
namespace Extract

/-- With no AND-gates every wire is an OR-sum of variables. -/
theorem isOrSum_of_andCard_zero {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (h : andCard p = 0) (w : Wire n gc) : IsOrSum p w := by
  intro L hL
  cases L with
  | inl j => exact ⟨j, rfl⟩
  | inr k =>
    exfalso
    have hand : (p.lines k).op = GateOp.and := oleaves_inr_is_and p w k hL
    simp only [andCard, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
      Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h k hand

/-- A circuit with no AND-gates cannot compute `T_n^2` for `n ≥ 2`. -/
theorem andCard_zero_not_threshold2 {n gc : ℕ} (p : Cslib.Circuits.Program signature n gc)
    (o : Wire n gc) (h : andCard p = 0) (hn : 2 ≤ n)
    (hcomp : ∀ x, pval p o x = threshold n 2 x) : False := by
  -- output is an OR-sum: pval true iff some x j true
  have hsum := isOrSum_of_andCard_zero p h o
  -- but T_n^2 at a weight-1 input is false, forcing ovars o = ∅
  have hempty : ovars p o = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have h1 : pval p o (bIndicator ({j} : Finset (Fin n))) = true :=
      (pval_orSum p hsum _).mpr ⟨j, hj, by simp [bIndicator_apply]⟩
    rw [hcomp, threshold_two_one hn j] at h1
    exact absurd h1 (by simp)
  -- then pval always false, contradicting T_n^2 at weight 2
  obtain ⟨x, hx⟩ : ∃ x : Fin n → Bool, weight x = 2 := by
    refine ⟨fun i => decide (i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩), ?_⟩
    rw [weight]
    rw [show (Finset.univ.filter (fun i : Fin n => decide (i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩) = true))
          = ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) from by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_true_eq]]
    rw [Finset.card_pair (by intro h; exact absurd (congrArg Fin.val h) (by simp))]
  have h2 : pval p o x = threshold n 2 x := hcomp x
  rw [show pval p o x = false from by
    rw [← Bool.not_eq_true]
    intro hc
    obtain ⟨j, hj, _⟩ := (pval_orSum p hsum x).mp hc
    rw [hempty] at hj; exact absurd hj (Finset.notMem_empty _)] at h2
  rw [show threshold n 2 x = true from by rw [threshold]; exact decide_eq_true (by omega)] at h2
  exact absurd h2 (by simp)

end Extract
end ThreshMon

namespace ThreshMon
open ThreshMon.Lin

theorem exists_min_lin {nr nc : ℕ} (A : Lin.BMat nr nc) (hrow : ∀ i, ∃ j, A i j = true) :
    ∃ C0 : Lin.Circuit nc, C0.equivComplexity = Lin.linComplexity A ∧ Lin.Computes C0 A := by
  have hne : { k | ∃ C : Lin.Circuit nc, C.equivComplexity = k ∧ Lin.Computes C A }.Nonempty :=
    ⟨_, Lin.Circuit.star A hrow, rfl, Lin.Circuit.star_computes A hrow⟩
  obtain ⟨C, hCeq, hCcomp⟩ := Nat.sInf_mem hne
  exact ⟨C, hCeq, hCcomp⟩

theorem theorem2_ii_unconditional (n : ℕ) (hn : 2 ≤ n) (c : Circuit n 1)
    (hc : c.Computes interp (single (threshold n 2))) :
    2*(n:ℝ) + Real.sqrt (2*(n:ℝ) - 4)/3 - 19/6 ≤ (c.size:ℝ) := by
  apply theorem2_ii_v2 n hn (fun c hc => Yao.horBound_cslib n hn c hc)
  intro c hc hLt
  set p := c.program with hp
  have hcomp : ∀ x, Extract.pval p (c.outputs ⟨0, by omega⟩) x = threshold n 2 x := by
    intro x
    show c.eval interp x ⟨0, by omega⟩ = threshold n 2 x
    have := hc x; rw [this]; rfl
  by_cases h3 : 3 ≤ n
  · have h2L : Extract.andCard p * 2 < n := by
      have hh := Extract.andCard_eq_circuitOpCount c; rw [hp, hh]; exact hLt
    set AT : Lin.BMat n (Extract.redSlots p).card := fun j cc => Extract.Ared p cc j
    have hrowAT : ∀ i, ∃ j, AT i j = true :=
      fun j => Extract.Ared_no_zero_col p (c.outputs ⟨0, by omega⟩) hn hcomp j
    have hcolAT : ∀ cc, ∃ j, AT j cc = true := fun cc => Extract.Ared_no_zero_row p cc
    have hincAT : Lin.RowsIncomparable AT :=
      Extract.Ared_rows_incomparable p (c.outputs ⟨0, by omega⟩) hn hcomp
    obtain ⟨C0, hC0eq, hC0comp⟩ := exists_min_lin AT hrowAT
    have hmm : (Extract.redSlots p).card ≤ 2 * circuitOpCount (σ := signature) isAnd c := by
      have h1 : (Extract.redSlots p).card ≤ (Lin.Circuit.Counting.andGateSet p).card * 2 := by
        calc (Extract.redSlots p).card
            ≤ (Finset.univ : Finset (Fin ((Lin.Circuit.Counting.andGateSet p).card * 2))).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = (Lin.Circuit.Counting.andGateSet p).card * 2 := by rw [Finset.card_univ, Fintype.card_fin]
      have h2 : (Lin.Circuit.Counting.andGateSet p).card = Extract.andCard p := Lin.Circuit.Counting.andGateSet_card p
      have h3' : Extract.andCard p = circuitOpCount (σ := signature) isAnd c := by rw [hp]; exact Extract.andCard_eq_circuitOpCount c
      calc (Extract.redSlots p).card ≤ (Lin.Circuit.Counting.andGateSet p).card * 2 := h1
        _ = 2 * Extract.andCard p := by rw [h2]; ring
        _ = 2 * circuitOpCount (σ := signature) isAnd c := by rw [h3']
    have hcost : Lin.linComplexity (Extract.Ared p) + circuitOpCount (σ := signature) isAnd c ≤ c.size := by
      have hbase := Extract.linComplexity_Ared_add_andCard_le p
      have hh : Extract.andCard p = circuitOpCount (σ := signature) isAnd c := by rw [hp]; exact Extract.andCard_eq_circuitOpCount c
      rw [hh] at hbase; exact hbase
    have hqAT : (Lin.Circuit.lightRows AT).card = (Lin.Circuit.lightRows (Extract.slotMat p)).card := by
      rw [Extract.lightRows_AredT_eq p, Extract.lightRows_slotMat]
    have hpAT : (Lin.Circuit.Counting.wt2 AT).card = (Lin.Circuit.Counting.weight2Rows (Extract.slotMat p)).card := by
      rw [show AT = (fun j cc => Extract.Ared p cc j) from rfl]; exact Extract.wt2_AredT_card_eq p
    refine hmat_of_slotdata n hn c hc hLt (Extract.redSlots p).card (Extract.Ared p) hmm
      (fun i => Extract.Ared_no_zero_row p i)
      (fun j => Extract.Ared_no_zero_col p (c.outputs ⟨0, by omega⟩) hn hcomp j) hincAT hcost
      ((Lin.Circuit.lightRows AT).card) ((Lin.Circuit.Counting.wt2 AT).card) (Extract.andCard p) ?_ ?_
      ?_ ?_ (rfl) ?_ ?_ C0 hC0eq hC0comp ?_ ?_
    · -- q ≤ 1
      rw [hqAT]; exact Extract.lightRows_slotMat_card_le_one p (c.outputs ⟨0, by omega⟩) h3 hcomp
    · -- pr ≤ 2*andCard − q  (i.e. p ≤ 2L − q with L = andCard)
      rw [hpAT, hqAT]
      have := Extract.slotMat_p_le_uncond p (c.outputs ⟨0, by omega⟩) hn hcomp
      rw [show circuitOpCount (σ := signature) isAnd c = Extract.andCard p from by rw [hp]; exact (Extract.andCard_eq_circuitOpCount c).symm]
      exact this
    · -- hrL : r = andCard ≤ L
      rw [show circuitOpCount (σ := signature) isAnd c = Extract.andCard p from by rw [hp]; exact (Extract.andCard_eq_circuitOpCount c).symm]
    · -- hr1 : 1 ≤ andCard
      have := Extract.two_le_andCard p (c.outputs ⟨0, by omega⟩) h3 hcomp
      omega
    · -- p ≤ n − q
      have hle := Extract.slotMat_p_le_uncond p (c.outputs ⟨0, by omega⟩) hn hcomp
      rw [hpAT, hqAT]
      have : (Lin.Circuit.Counting.weight2Rows (Extract.slotMat p)).card ≤ n - (Lin.Circuit.lightRows (Extract.slotMat p)).card := by
        have h2L' : 2 * Extract.andCard p - (Lin.Circuit.lightRows (Extract.slotMat p)).card ≤ n - (Lin.Circuit.lightRows (Extract.slotMat p)).card := by omega
        omega
      exact this
    · -- r + q ≤ n   (r = andCard, q ≤ 1, 2*andCard < n)
      rw [hqAT]
      have hq1' : (Lin.Circuit.lightRows (Extract.slotMat p)).card ≤ 1 :=
        Extract.lightRows_slotMat_card_le_one p (c.outputs ⟨0, by omega⟩) h3 hcomp
      omega
    · -- hr : ∀ σ ∈ B1, famRows σ ≤ r = andCard
      intro ρ hρ σ _
      have hfam := Extract.famRows_AredT_card_le p (c.outputs ⟨0, by omega⟩) hn hcomp h3 σ
      rw [show (fun j c => Extract.Ared p c j) = AT from rfl] at hfam
      exact hfam
    · -- hp : wt2 AT ≤ pr (= wt2 AT count)
      exact le_refl _
  · -- n = 2 with 2L < n = 2 forces L = 0, contradicting that T_2^2 needs an AND gate
    exfalso
    have hn2 : n = 2 := by omega
    subst hn2
    have hL0 : Extract.andCard p = 0 := by
      have := Extract.andCard_eq_circuitOpCount c
      rw [hp, this]; omega
    exact Extract.andCard_zero_not_threshold2 p (c.outputs ⟨0, by omega⟩) hL0 hn hcomp
  · exact hc

end ThreshMon

