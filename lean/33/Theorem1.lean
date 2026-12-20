/-
Copyright (c) 2026 ReasLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ThreshMon.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Sergeev's Theorem 1: complexity of the threshold operators `S_k^n`

Every quantitative bound of the project is collected here, all proved from the definitions in
`ThreshMon/Basic.lean`:

* the `2n + O(√n)` bound for the threshold-two *function*, `C(T_n^2) ≤ 2n + 14√n + 40`
  (`threshold_two_complexity_le_sqrt`);
* the tight `2n + O(√n)` bound for the *operator* `S_2^n = (T_n^1, T_n^2)`,
  `C(S_2^n) ≤ 2n + 7√n` (`opComplexity_two_le_sqrt`);
* the coarse `C(S_2^n) ≤ 3n + 14√n + 39` (`opComplexity_two_le_concrete`);
* **Theorem 1 (i)**: `C(S_k^n) ≤ 2·p_k·n + A_k·√n` for `2^p ≤ k < 3·2^{p-1}`
  (`theorem1_i_unconditional`, `theorem1_i_unconditional_paper_form`), with no hypotheses — the
  base-regime constant `b_k` is supplied explicitly (`baseConst`, `hbase_baseConst`);
* **Theorem 1 (ii)**: `C(S_k^n) ≤ (2·p_k + 1)·n + a_k·⌈log₂ n⌉^{p_k}` for `3·2^{p-1} ≤ k`
  (`theorem1_ii_unconditional`, `theorem1_ii_unconditional_paper_form`);
* the combination of both regimes for every constant `k ≥ 2` (`theorem1_unconditional`,
  `regime_partition`), giving Sergeev's `2 p_k · n + o(n)`.
-/

/-!
# The `2n + O(sqrt n)` bound for `T_n^2`

Combining the grid factorisation (`threshold_two_factor`) with `C(T_m^2) <= 3m - 4`, choosing
`q = n.sqrt + 1` (so `q <= n` and `p = ceil(n/q) <= q` for `n >= 4`), gives
`C(T_n^2) <= 2n + 14 * sqrt(n) + 40`.

## Main results

* `ThreshMon.threshold_two_complexity_le_sqrt`: `C(T_n^2) <= 2n + 14 * sqrt(n) + 40` for `n >= 4`.
-/

/-!
# The threshold operator `S_k^n` and the pair-splitting recursion

Sergeev's *On the complexity of monotone circuits for threshold symmetric Boolean functions*
introduces the `(k,n)`-operator `S_k^n = (T_n^1, …, T_n^k)` and computes its monotone complexity
`C(S_k^n)` up to a lower-order term.  Below we set up `S_k^n` and its complexity and prove the
central *pair-splitting recursion* (equation (5) of the paper)

  `C(S_k^n) ≤ C(S_k^{⌈n/2⌉}) + C(S_{⌊k/2⌋}^{⌊n/2⌋}) + 2⌊n/2⌋ + b_k`,

with `b_k = C(S_k^{⌊3k/2⌋})` the cost of the "merge" operator that re-thresholds the concatenation
of the maxima-operator and the minima-operator outputs.

## Strategy

Split the `n` inputs into `⌊n/2⌋` ordered pairs plus (when `n` is odd) one leftover variable.
Write `maxVec` for the vector of pair-maxima (with the leftover as an extra entry) and `minVec`
for the pair-minima.  Since `x` has `M` true entries among the maxima and `N` among the minima
with `M + N = weight x` and `N ≤ M`, the count of true entries of `x` at threshold `j` is recovered
from the `k` thresholds of the maxima and the `⌊k/2⌋` thresholds of the minima:

  `weight x ≥ j  ↔  min M k + min N ⌊k/2⌋ ≥ j`   (for `j ≤ k`).

Hence `S_k^n(x)` is the merge operator `S_k^{k+⌊k/2⌋}` applied to
`(S_k^{⌈n/2⌉}(maxVec), S_{⌊k/2⌋}^{⌊n/2⌋}(minVec))`.

## Main results

* `ThreshMon.weight_split`, `ThreshMon.weightVec_le`: the weight of `x` splits into the maxima and
  minima weights, with the minima weight at most the maxima weight.
* `ThreshMon.opThreshold_merge`: the pointwise merger identity
  `S_k^n x j = [ min M k + min N ⌊k/2⌋ ≥ j+1 ]`.
* `ThreshMon.opThreshold_decomp`: `S_k^n = S_k^{k+⌊k/2⌋} ∘ mergeIn ∘ pairMap`.
* `ThreshMon.pairMap_ecomplexity`: the pair maxima/minima cost `2⌊n/2⌋` gates.
* `ThreshMon.opComplexity_rec`: the pair-splitting recursion (equation (5)).
* `ThreshMon.log2_half_succ`: `⌊log₂(k/2)⌋ + 1 = ⌊log₂ k⌋`, which closes the induction.
* `ThreshMon.opComplexity_one_le`: the base case `C(S_1^n) = n - 1`.
-/

namespace ThreshMon


open Cslib.Circuits

/-- The `0/1` indicator of a Boolean. -/
def ind (b : Bool) : ℕ := if b then 1 else 0

/-- The `i`-th coordinate of `x` as a total Boolean function (`false` off the end). -/
def xb {n : ℕ} (x : Fin n → Bool) (i : ℕ) : Bool := if h : i < n then x ⟨i, h⟩ else false

/-- The maximum of the `i`-th input pair. -/
def pmax (n : ℕ) (x : Fin n → Bool) (i : ℕ) : Bool := xb x (2*i) || xb x (2*i+1)

/-- The minimum of the `i`-th input pair. -/
def pmin (n : ℕ) (x : Fin n → Bool) (i : ℕ) : Bool := xb x (2*i) && xb x (2*i+1)

/-- The vector of pair maxima, of length `⌈n/2⌉` (the leftover variable, when `n` is odd, becomes
the last entry). -/
def maxVec {n : ℕ} (x : Fin n → Bool) : Fin ((n+1)/2) → Bool := fun i => pmax n x i.val

/-- The vector of pair minima, of length `⌊n/2⌋`. -/
def minVec {n : ℕ} (x : Fin n → Bool) : Fin (n/2) → Bool := fun i => pmin n x i.val

/-- The threshold operator `S_k^n = (T_n^1, …, T_n^k)`; output `j` is `T_n^{j+1}`. -/
def opThreshold (n k : ℕ) : (Fin n → Bool) → Fin k → Bool :=
  fun x j => decide (weight x ≥ j.val + 1)

/-- The monotone complexity `C(S_k^n)` of the operator `S_k^n`. -/
noncomputable def opComplexity (n k : ℕ) : ℕ∞ :=
  ecomplexity interp (opThreshold n k)

theorem weight_eq_sum (n : ℕ) (x : Fin n → Bool) :
    weight x = ∑ i : Fin n, ind (x i) := by
  unfold weight ind
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem weight_maxVec (n : ℕ) (x : Fin n → Bool) :
    weight (maxVec x) = ∑ i ∈ Finset.range ((n+1)/2), ind (pmax n x i) := by
  rw [weight_eq_sum]; simp only [maxVec]
  rw [Fin.sum_univ_eq_sum_range (f := fun i => ind (pmax n x i))]

theorem weight_minVec (n : ℕ) (x : Fin n → Bool) :
    weight (minVec x) = ∑ i ∈ Finset.range (n/2), ind (pmin n x i) := by
  rw [weight_eq_sum]; simp only [minVec]
  rw [Fin.sum_univ_eq_sum_range (f := fun i => ind (pmin n x i))]

theorem weight_range (n : ℕ) (x : Fin n → Bool) :
    weight x = ∑ i ∈ Finset.range n, ind (xb x i) := by
  rw [weight_eq_sum]
  have h1 : (∑ i : Fin n, ind (x i)) = ∑ i : Fin n, ind (xb x (i:ℕ)) := by
    apply Finset.sum_congr rfl; intro i _; congr 1
    rw [xb, dif_pos i.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range (f := fun k => ind (xb x k)) n]

theorem ind_or_and (a b : Bool) : ind (a || b) + ind (a && b) = ind a + ind b := by
  cases a <;> cases b <;> rfl

theorem ind_le_of_sub {a b : Bool} (h : a = true → b = true) : ind a ≤ ind b := by
  cases a <;> cases b <;> simp_all [ind]

theorem pmin_le_pmax (n : ℕ) (x : Fin n → Bool) (i : ℕ) : ind (pmin n x i) ≤ ind (pmax n x i) := by
  apply ind_le_of_sub; intro h
  unfold pmin at h; unfold pmax
  rw [Bool.and_eq_true] at h
  rw [Bool.or_eq_true]; exact Or.inl h.1

theorem sum_split_pairs (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i)
    = (∑ i ∈ Finset.range ((n+1)/2), f (2*i)) + (∑ i ∈ Finset.range (n/2), f (2*i+1)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih1]
    have e1 : (n+2+1)/2 = (n+1)/2 + 1 := by omega
    have e2 : (n+2)/2 = n/2 + 1 := by omega
    rw [e1, e2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hcases : (2*((n+1)/2) = n ∧ 2*(n/2)+1 = n+1) ∨ (2*((n+1)/2) = n+1 ∧ 2*(n/2)+1 = n) := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; omega
      · right; omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> ring

theorem pair_sum_eq (n : ℕ) (x : Fin n → Bool) :
    (∑ i ∈ Finset.range (n/2), (ind (xb x (2*i)) + ind (xb x (2*i+1))))
      = (∑ i ∈ Finset.range (n/2), ind (pmax n x i))
        + (∑ i ∈ Finset.range (n/2), ind (pmin n x i)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  unfold pmax pmin
  exact (ind_or_and _ _).symm

theorem weight_split (n : ℕ) (x : Fin n → Bool) :
    weight x = weight (maxVec x) + weight (minVec x) := by
  rw [weight_maxVec, weight_minVec, weight_range]
  rw [sum_split_pairs (fun i => ind (xb x i)) n]
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hMN : (n+1)/2 = n/2 := by omega
    rw [hMN, ← Finset.sum_add_distrib, pair_sum_eq]
  · have hM : (n+1)/2 = n/2 + 1 := by omega
    have h2N : 2*(n/2) = n - 1 := by omega
    have hxf : xb x n = false := by unfold xb; rw [dif_neg]; omega
    have hpm : pmax n x (n/2) = xb x (2*(n/2)) := by
      unfold pmax; rw [h2N, show n - 1 + 1 = n from by omega, hxf]; simp
    rw [hM, Finset.sum_range_succ (f := fun i => ind (xb x (2*i))),
        Finset.sum_range_succ (f := fun i => ind (pmax n x i)), hpm]
    have hAB : (∑ i ∈ Finset.range (n/2), ind (xb x (2*i)))
        + (∑ i ∈ Finset.range (n/2), ind (xb x (2*i+1)))
        = (∑ i ∈ Finset.range (n/2), ind (pmax n x i))
          + (∑ i ∈ Finset.range (n/2), ind (pmin n x i)) := by
      have hh := pair_sum_eq n x
      rwa [Finset.sum_add_distrib] at hh
    omega

theorem weightVec_le (n : ℕ) (x : Fin n → Bool) :
    weight (minVec x) ≤ weight (maxVec x) := by
  rw [weight_minVec, weight_maxVec]
  calc (∑ i ∈ Finset.range (n/2), ind (pmin n x i))
      ≤ ∑ i ∈ Finset.range (n/2), ind (pmax n x i) :=
        Finset.sum_le_sum (fun i _ => pmin_le_pmax n x i)
    _ ≤ ∑ i ∈ Finset.range ((n+1)/2), ind (pmax n x i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi; rw [Finset.mem_range] at *; omega
        · intro i _ _; exact Nat.zero_le _


/-! ### Weights of the operator and its merger -/

/-- The weight of an `S_k^n` output vector is `min (weight x) k`. -/
theorem weight_opThreshold (n k : ℕ) (x : Fin n → Bool) :
    weight (opThreshold n k x) = min (weight x) k := by
  rw [weight_eq_sum]
  have hterm : ∀ j : Fin k, ind (opThreshold n k x j) = (if j.val + 1 ≤ weight x then 1 else 0) := by
    intro j; unfold ind opThreshold
    by_cases h : j.val + 1 ≤ weight x <;> simp [h] <;> omega
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (f := fun i => if i + 1 ≤ weight x then (1:ℕ) else 0) k]
  rw [Finset.sum_boole]
  have hset : (Finset.range k).filter (fun i => i + 1 ≤ weight x) = Finset.range (min (weight x) k) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hset]; simp

/-- The weight of a concatenation of two Boolean vectors. -/
theorem weight_append {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    weight (Fin.append u v) = weight u + weight v := by
  rw [weight_eq_sum, weight_eq_sum, weight_eq_sum, Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; rw [Fin.append_left]
  · apply Finset.sum_congr rfl; intro i _; rw [Fin.append_right]

/-- The arithmetic core of the merger: for `N ≤ M` and `W = M + N`,
`min W k = min (min M k + min N ⌊k/2⌋) k`. -/
theorem merge_arith (W M N k : ℕ) (hMN : N ≤ M) (hW : W = M + N) :
    min W k = min (min M k + min N (k/2)) k := by omega

/-- The pointwise merger identity: the `j`-th output of `S_k^n` is the `j`-th threshold of the
concatenation `(S_k^{⌈n/2⌉}(maxVec), S_{⌊k/2⌋}^{⌊n/2⌋}(minVec))`. -/
theorem opThreshold_merge (n k : ℕ) (x : Fin n → Bool) (j : Fin k) :
    opThreshold n k x j =
      decide (weight (Fin.append (opThreshold ((n+1)/2) k (maxVec x))
                            (opThreshold (n/2) (k/2) (minVec x))) ≥ j.val + 1) := by
  simp only [opThreshold]
  rw [weight_append, weight_opThreshold, weight_opThreshold, weight_split]
  have h := merge_arith (weight (maxVec x) + weight (minVec x)) (weight (maxVec x)) (weight (minVec x)) k
    (weightVec_le n x) rfl
  have key : (↑j + 1 ≤ weight (maxVec x) + weight (minVec x))
      ↔ (↑j + 1 ≤ min (weight (maxVec x)) k + min (weight (minVec x)) (k/2)) := by
    have h1 : (↑j + 1 ≤ min (weight (maxVec x) + weight (minVec x)) k) ↔ (↑j + 1 ≤ weight (maxVec x) + weight (minVec x)) := by
      omega
    rw [h] at h1; omega
  simp only [decide_eq_decide]
  exact key

/-! ### Synthesising the pair maxima and minima -/

theorem pmax_synthesis (n : ℕ) (i : ℕ) (h2 : 2*i < n) (h3 : 2*i+1 < n) :
    Synthesis interp (inputs n) {fun x : Fin n → Bool => pmax n x i} 1 := by
  have ha : Synthesis interp (inputs n) {fun x : Fin n → Bool => x ⟨2*i, h2⟩} 0 :=
    Synthesis.of_mem ⟨⟨2*i, h2⟩, rfl⟩
  have hb : Synthesis interp (inputs n) {fun x : Fin n → Bool => x ⟨2*i+1, h3⟩} 0 :=
    Synthesis.of_mem ⟨⟨2*i+1, h3⟩, rfl⟩
  have h := synthesis_or ha hb
  convert h using 2 with x
  simp [pmax, xb, dif_pos h2, dif_pos h3]

theorem pmax_synthesis_single (n : ℕ) (i : ℕ) (h2 : 2*i < n) (h3 : ¬ 2*i+1 < n) :
    Synthesis interp (inputs n) {fun x : Fin n → Bool => pmax n x i} 0 := by
  have ha : Synthesis interp (inputs n) {fun x : Fin n → Bool => x ⟨2*i, h2⟩} 0 :=
    Synthesis.of_mem ⟨⟨2*i, h2⟩, rfl⟩
  convert ha using 2 with x
  simp [pmax, xb, dif_pos h2, dif_neg h3]

theorem pmin_synthesis (n : ℕ) (i : ℕ) (h2 : 2*i < n) (h3 : 2*i+1 < n) :
    Synthesis interp (inputs n) {fun x : Fin n → Bool => pmin n x i} 1 := by
  have ha : Synthesis interp (inputs n) {fun x : Fin n → Bool => x ⟨2*i, h2⟩} 0 :=
    Synthesis.of_mem ⟨⟨2*i, h2⟩, rfl⟩
  have hb : Synthesis interp (inputs n) {fun x : Fin n → Bool => x ⟨2*i+1, h3⟩} 0 :=
    Synthesis.of_mem ⟨⟨2*i+1, h3⟩, rfl⟩
  have h := synthesis_and ha hb
  convert h using 2 with x
  simp [pmin, xb, dif_pos h2, dif_pos h3]

theorem pmax_cost (n : ℕ) (i : Fin ((n+1)/2)) :
    Synthesis interp (inputs n) {fun x : Fin n → Bool => maxVec x i} (if 2*i.val+1 < n then 1 else 0) := by
  simp only [maxVec]
  by_cases h3 : 2*i.val + 1 < n
  · rw [if_pos h3]; exact pmax_synthesis n i.val (by omega) h3
  · rw [if_neg h3]; exact pmax_synthesis_single n i.val (by omega) h3

theorem pmin_cost (n : ℕ) (i : Fin (n/2)) :
    Synthesis interp (inputs n) {fun x : Fin n → Bool => minVec x i} 1 := by
  simp only [minVec]
  exact pmin_synthesis n i.val (by omega) (by omega)

theorem maxVec_synthesis (n : ℕ) :
    Synthesis interp (inputs n) (Set.range (fun i : Fin ((n+1)/2) => fun x => maxVec x i)) (n/2) := by
  have h := Synthesis.family (I := interp) (s := inputs n)
    (fun (i : Fin ((n+1)/2)) => fun x : Fin n → Bool => maxVec x i)
    (fun i => if 2*i.val+1 < n then 1 else 0) (fun i => pmax_cost n i)
  refine h.mono Set.Subset.rfl Set.Subset.rfl ?_
  rw [Finset.sum_boole]
  have hset : (Finset.univ : Finset (Fin ((n+1)/2))).filter (fun i => 2*i.val+1 < n)
      = (Finset.univ : Finset (Fin ((n+1)/2))).filter (fun i => i.val < n/2) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hset]
  have hinj : Set.InjOn (fun i : Fin ((n+1)/2) => i.val)
      ↑((Finset.univ : Finset (Fin ((n+1)/2))).filter (fun i => i.val < n/2)) := by
    intro a _ b _ hab; exact Fin.ext hab
  rw [← Finset.card_image_of_injOn hinj]
  have himg : (Finset.image (fun i : Fin ((n+1)/2) => i.val)
      ((Finset.univ : Finset (Fin ((n+1)/2))).filter (fun i => i.val < n/2))) = Finset.range (n/2) := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [himg, Finset.card_range]; simp

theorem minVec_synthesis (n : ℕ) :
    Synthesis interp (inputs n) (Set.range (fun i : Fin (n/2) => fun x => minVec x i)) (n/2) := by
  have h := Synthesis.family (I := interp) (s := inputs n)
    (fun (i : Fin (n/2)) => fun x : Fin n → Bool => minVec x i)
    (fun _ => 1) (fun i => pmin_cost n i)
  simpa using h

/-! ### The pair-splitting recursion -/

def pairMap {n : ℕ} (x : Fin n → Bool) : Fin ((n+1)/2 + n/2) → Bool :=
  Fin.append (maxVec x) (minVec x)

def mergeIn {n k : ℕ} (u : Fin ((n+1)/2 + n/2) → Bool) : Fin (k + k/2) → Bool :=
  Fin.append (opThreshold ((n+1)/2) k (fun r => u (Fin.castAdd (n/2) r)))
             (opThreshold (n/2) (k/2) (fun c => u (Fin.natAdd ((n+1)/2) c)))

theorem mergeIn_pairMap {n k : ℕ} (x : Fin n → Bool) :
    mergeIn (k := k) (pairMap x)
      = Fin.append (opThreshold ((n+1)/2) k (maxVec x)) (opThreshold (n/2) (k/2) (minVec x)) := by
  unfold mergeIn
  congr 2
  · funext r; unfold pairMap; rw [Fin.append_left]
  · funext c; unfold pairMap; rw [Fin.append_right]

theorem opThreshold_decomp (n k : ℕ) (x : Fin n → Bool) :
    opThreshold (k + k/2) k (mergeIn (n := n) (k := k) (pairMap x)) = opThreshold n k x := by
  funext j
  rw [mergeIn_pairMap]
  show decide (weight (Fin.append (opThreshold ((n+1)/2) k (maxVec x))
                          (opThreshold (n/2) (k/2) (minVec x))) ≥ j.val + 1)
       = decide (weight x ≥ j.val + 1)
  rw [weight_append, weight_opThreshold, weight_opThreshold]
  conv_rhs => rw [weight_split n x]
  have key : (j.val + 1 ≤ min (weight (maxVec x)) k + min (weight (minVec x)) (k/2))
      ↔ (j.val + 1 ≤ weight (maxVec x) + weight (minVec x)) := by
    have hM := weightVec_le n x
    have hj : j.val + 1 ≤ k := by omega
    constructor <;> intro hh <;> omega
  simp only [decide_eq_decide]
  exact key

theorem pairMap_ecomplexity (n : ℕ) :
    ecomplexity interp (pairMap (n := n)) ≤ ((2*(n/2) : ℕ) : ℕ∞) := by
  have h := ecomplexity_append_le (I := interp)
    (f := fun x : Fin n → Bool => maxVec x) (g := fun x : Fin n → Bool => minVec x)
  refine h.trans ?_
  have h1 : ecomplexity interp (fun x : Fin n → Bool => maxVec x) ≤ ((n/2 : ℕ) : ℕ∞) := by
    obtain ⟨c, hc, hsize⟩ := Synthesis.exists_circuit_outputs (f := fun i x => maxVec x i)
      (maxVec_synthesis n)
    exact (ecomplexity_le_of_computes c hc).trans (by exact_mod_cast hsize)
  have h2 : ecomplexity interp (fun x : Fin n → Bool => minVec x) ≤ ((n/2 : ℕ) : ℕ∞) := by
    obtain ⟨c, hc, hsize⟩ := Synthesis.exists_circuit_outputs (f := fun i x => minVec x i)
      (minVec_synthesis n)
    exact (ecomplexity_le_of_computes c hc).trans (by exact_mod_cast hsize)
  calc ecomplexity interp (fun x : Fin n → Bool => maxVec x) + ecomplexity interp (fun x : Fin n → Bool => minVec x)
      ≤ ((n/2 : ℕ) : ℕ∞) + ((n/2 : ℕ) : ℕ∞) := add_le_add h1 h2
    _ = ((2*(n/2) : ℕ) : ℕ∞) := by push_cast; ring

theorem mergeIn_left_ecomplexity (n k : ℕ) :
    ecomplexity interp (fun u : Fin ((n+1)/2 + n/2) → Bool =>
        opThreshold ((n+1)/2) k (fun r => u (Fin.castAdd (n/2) r)))
      ≤ ecomplexity interp (opThreshold ((n+1)/2) k) := by
  have hcomp := ecomplexity_comp_le (I := interp)
    (f := fun u : Fin ((n+1)/2 + n/2) → Bool => fun r : Fin ((n+1)/2) => u (Fin.castAdd (n/2) r))
    (g := opThreshold ((n+1)/2) k)
  have hf : ecomplexity interp (fun u : Fin ((n+1)/2 + n/2) → Bool =>
      fun r : Fin ((n+1)/2) => u (Fin.castAdd (n/2) r)) = 0 := by
    have h := ecomplexity_wiring (I := interp) (select := fun r : Fin ((n+1)/2) => Fin.castAdd (n/2) r)
    convert h using 2; funext u r; rfl
  rw [hf, zero_add] at hcomp
  convert hcomp using 2; funext u i; rfl

theorem mergeIn_right_ecomplexity (n k : ℕ) :
    ecomplexity interp (fun u : Fin ((n+1)/2 + n/2) → Bool =>
        opThreshold (n/2) (k/2) (fun c => u (Fin.natAdd ((n+1)/2) c)))
      ≤ ecomplexity interp (opThreshold (n/2) (k/2)) := by
  have hcomp := ecomplexity_comp_le (I := interp)
    (f := fun u : Fin ((n+1)/2 + n/2) → Bool => fun c : Fin (n/2) => u (Fin.natAdd ((n+1)/2) c))
    (g := opThreshold (n/2) (k/2))
  have hf : ecomplexity interp (fun u : Fin ((n+1)/2 + n/2) → Bool =>
      fun c : Fin (n/2) => u (Fin.natAdd ((n+1)/2) c)) = 0 := by
    have h := ecomplexity_wiring (I := interp) (select := fun c : Fin (n/2) => Fin.natAdd ((n+1)/2) c)
    convert h using 2; funext u c; rfl
  rw [hf, zero_add] at hcomp
  convert hcomp using 2; funext u i; rfl

theorem mergeIn_ecomplexity (n k : ℕ) :
    ecomplexity interp (mergeIn (n := n) (k := k)) ≤
      ecomplexity interp (opThreshold ((n+1)/2) k) + ecomplexity interp (opThreshold (n/2) (k/2)) := by
  have h := ecomplexity_append_le (I := interp)
    (f := fun u : Fin ((n+1)/2 + n/2) → Bool => opThreshold ((n+1)/2) k (fun r => u (Fin.castAdd (n/2) r)))
    (g := fun u : Fin ((n+1)/2 + n/2) → Bool => opThreshold (n/2) (k/2) (fun c => u (Fin.natAdd ((n+1)/2) c)))
  exact h.trans (add_le_add (mergeIn_left_ecomplexity n k) (mergeIn_right_ecomplexity n k))

-- opThreshold = single output composition helper:
-- opThreshold (k+k/2) k as a map. The recursion:
theorem opComplexity_rec (n k : ℕ) :
    opComplexity n k ≤
      ((2*(n/2) : ℕ) : ℕ∞) + opComplexity ((n+1)/2) k + opComplexity (n/2) (k/2)
        + ecomplexity interp (opThreshold (k + k/2) k) := by
  unfold opComplexity
  -- S_k^n = g o (mergeIn o pairMap)
  have hcomp := ecomplexity_comp_le (I := interp)
    (f := fun x : Fin n → Bool => mergeIn (n := n) (k := k) (pairMap x))
    (g := opThreshold (k + k/2) k)
  -- the composite equals opThreshold n k
  have heq : (opThreshold (k + k/2) k) ∘ (fun x : Fin n → Bool => mergeIn (n := n) (k := k) (pairMap x))
      = opThreshold n k := by
    funext x j; exact congrFun (opThreshold_decomp n k x) j
  rw [heq] at hcomp
  -- bound the inner by pairMap + mergeIn
  have hinner := ecomplexity_comp_le (I := interp)
    (f := pairMap (n := n)) (g := mergeIn (n := n) (k := k))
  have hp := pairMap_ecomplexity n
  have hm := mergeIn_ecomplexity n k
  calc ecomplexity interp (opThreshold n k)
      ≤ ecomplexity interp (fun x : Fin n → Bool => mergeIn (n := n) (k := k) (pairMap x))
          + ecomplexity interp (opThreshold (k + k/2) k) := hcomp
    _ ≤ (ecomplexity interp (pairMap (n := n)) + ecomplexity interp (mergeIn (n := n) (k := k)))
          + ecomplexity interp (opThreshold (k + k/2) k) := by
        have : ecomplexity interp (fun x : Fin n → Bool => mergeIn (n := n) (k := k) (pairMap x))
            = ecomplexity interp (mergeIn (n := n) (k := k) ∘ pairMap (n := n)) := rfl
        rw [this]; gcongr
    _ ≤ (((2*(n/2) : ℕ) : ℕ∞) + (ecomplexity interp (opThreshold ((n+1)/2) k)
            + ecomplexity interp (opThreshold (n/2) (k/2))))
          + ecomplexity interp (opThreshold (k + k/2) k) := by
        gcongr
    _ = ((2*(n/2) : ℕ) : ℕ∞) + ecomplexity interp (opThreshold ((n+1)/2) k)
          + ecomplexity interp (opThreshold (n/2) (k/2)) + ecomplexity interp (opThreshold (k + k/2) k) := by
        ring
/-- `⌊log₂(k/2)⌋ + 1 = ⌊log₂ k⌋` for `k ≥ 2`: the binary log drops by exactly one on halving. -/
theorem log2_half_succ (k : ℕ) (h : 2 ≤ k) : Nat.log2 (k/2) + 1 = Nat.log2 k := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log_div_base]
  have hlog : 0 < Nat.log 2 k := Nat.log_pos_iff.mpr ⟨h, by decide⟩
  omega

theorem log2_self_le (k : ℕ) : Nat.log2 k ≤ k := by
  rw [Nat.log2_eq_log_two]; exact Nat.log_le_self 2 k

/-- `S_1^n` is the single threshold `T_n^1`, so it is the disjunction. -/
theorem opThreshold_one_eq (n : ℕ) : opThreshold n 1 = single (threshold n 1) := by
  funext x j
  have hj : j = ⟨0, by omega⟩ := by ext; omega
  simp [opThreshold, threshold, single, hj]

theorem opComplexity_one (n : ℕ) : opComplexity n 1 = complexity (threshold n 1) := by
  unfold opComplexity complexity
  rw [opThreshold_one_eq]

/-- The base case of the induction: `C(S_1^n) = C(T_n^1) ≤ n - 1`. -/
theorem opComplexity_one_le (n : ℕ) (hn : 1 ≤ n) : opComplexity n 1 ≤ ((n - 1 : ℕ) : ℕ∞) := by
  rw [opComplexity_one]; exact ThreshMon.threshold_one_complexity_le hn

end ThreshMon

namespace ThreshMon
open Cslib.Circuits

def prefixCount {n : ℕ} (i : ℕ) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun t : Fin n => t.val < i ∧ x t = true)).card

def thr {n : ℕ} (i j : ℕ) (x : Fin n → Bool) : Bool := decide (j ≤ prefixCount i x)

theorem prefixCount_succ {n : ℕ} (i : ℕ) (hi : i < n) (x : Fin n → Bool) :
    prefixCount (i+1) x = prefixCount i x + (if x ⟨i, hi⟩ then 1 else 0) := by
  unfold prefixCount
  by_cases hx : x ⟨i, hi⟩ = true
  · have hset : (Finset.univ.filter (fun t : Fin n => t.val < i+1 ∧ x t = true))
         = insert ⟨i, hi⟩ (Finset.univ.filter (fun t : Fin n => t.val < i ∧ x t = true)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, true_and]
      constructor
      · rintro ⟨hlt, htx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr ⟨h, htx⟩
        · exact Or.inl (Fin.ext h)
      · rintro (h | ⟨hlt, htx⟩)
        · subst h; exact ⟨Nat.lt_succ_self i, hx⟩
        · exact ⟨by omega, htx⟩
    rw [hset]
    have hnot : ⟨i, hi⟩ ∉ (Finset.univ.filter (fun t : Fin n => t.val < i ∧ x t = true)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [Finset.card_insert_of_notMem hnot, if_pos hx]
  · have hset : (Finset.univ.filter (fun t : Fin n => t.val < i+1 ∧ x t = true))
         = (Finset.univ.filter (fun t : Fin n => t.val < i ∧ x t = true)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, htx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact ⟨h, htx⟩
        · rw [show t = ⟨i, hi⟩ from Fin.ext h] at htx; exact absurd htx hx
      · rintro ⟨hlt, htx⟩; exact ⟨by omega, htx⟩
    rw [hset, if_neg hx, Nat.add_zero]

-- pure arithmetic: (j<=c+1) <-> (j<=c) or (j-1<=c)
theorem arith_step (j c : ℕ) : (j ≤ c + 1) ↔ (j ≤ c ∨ j - 1 ≤ c) := by
  constructor
  · intro h
    by_cases hj : j ≤ c
    · exact Or.inl hj
    · right
      have : j = c + 1 := by omega
      omega
  · rintro (h | h) <;> omega

theorem thr_step {n : ℕ} (i : ℕ) (hi : i < n) (x : Fin n → Bool) (j : ℕ) :
    thr (i+1) j x = (thr i j x || (thr i (j-1) x && x ⟨i, hi⟩)) := by
  unfold thr
  rw [prefixCount_succ i hi x]
  by_cases hx : x ⟨i, hi⟩ = true
  · rw [if_pos hx, hx, Bool.and_true]
    rw [show decide (j ≤ prefixCount i x + 1) = (decide (j ≤ prefixCount i x) || decide (j-1 ≤ prefixCount i x)) from by
      rw [← Bool.decide_or]; exact decide_eq_decide.mpr (arith_step j (prefixCount i x))]
  · rw [if_neg hx, Nat.add_zero]
    have hxf : x ⟨i, hi⟩ = false := by rw [Bool.not_eq_true] at hx; exact hx
    rw [hxf, Bool.and_false, Bool.or_false]

end ThreshMon

namespace ThreshMon
open Cslib.Circuits

open Cslib.Circuits in
/-- Conjunction of the variables in `S`, as a Boolean function. -/
def andSet {n : ℕ} (S : Finset (Fin n)) : (Fin n → Bool) → Bool :=
  fun z => decide (∀ i ∈ S, z i = true)

open Cslib.Circuits

def jSets (n j : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = j)

@[simp] theorem mem_jSets {n j : ℕ} {S : Finset (Fin n)} :
    S ∈ jSets n j ↔ S.card = j := by simp [jSets]

theorem jSets_card_le (n j : ℕ) : (jSets n j).card ≤ 2 ^ n := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Finset (Fin n))) (fun S => S.card = j)
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h
  exact h

theorem jSets_nonempty {n j : ℕ} (hj : j ≤ n) : (jSets n j).Nonempty := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (by simpa using hj)
  exact ⟨S, by simp [hS]⟩

theorem synth_orFinset_gen {n : ℕ} {ι : Type} (idx : Finset ι) (hne : idx.Nonempty)
    (f : ι → (Fin n → Bool) → Bool) (c : ℕ)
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
      have hstep : Synthesis interp (inputs n) {fun x => f a x || g x}
          (c + (s.card * c + (s.card - 1)) + 1) :=
        synthesis_or (h a (by simp)) hgS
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
      · have hs1 : s.card + 1 - 1 = s.card := by omega
        have hgoal : c + (s.card * c + (s.card - 1)) + 1
            = (s.card + 1) * c + (s.card + 1 - 1) := by
          rw [hs1]
          have hk : 0 < s.card := Finset.Nonempty.card_pos hsne
          have hk' : s.card - 1 + 1 = s.card := Nat.sub_add_cancel hk
          ring_nf; omega
        simpa [hgoal] using hstep

theorem synth_andFinset_gen {n : ℕ} {ι : Type} (idx : Finset ι) (hne : idx.Nonempty)
    (f : ι → (Fin n → Bool) → Bool) (c : ℕ)
    (h : ∀ i ∈ idx, Synthesis interp (inputs n) {f i} c) :
    ∃ g : (Fin n → Bool) → Bool, (∀ x, g x = true ↔ ∀ i ∈ idx, f i x = true) ∧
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
      have hstep : Synthesis interp (inputs n) {fun x => f a x && g x}
          (c + (s.card * c + (s.card - 1)) + 1) :=
        synthesis_and (h a (by simp)) hgS
      refine ⟨fun x => f a x && g x, ?_, ?_⟩
      · intro x
        rw [Bool.and_eq_true, hg x, Finset.forall_mem_insert]
      · have hs1 : s.card + 1 - 1 = s.card := by omega
        have hgoal : c + (s.card * c + (s.card - 1)) + 1
            = (s.card + 1) * c + (s.card + 1 - 1) := by
          rw [hs1]
          have hk : 0 < s.card := Finset.Nonempty.card_pos hsne
          have hk' : s.card - 1 + 1 = s.card := Nat.sub_add_cancel hk
          ring_nf; omega
        simpa [hgoal] using hstep

theorem andSet_synthesis {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    Synthesis interp (inputs n) {andSet S} (S.card - 1) := by
  obtain ⟨g, hg, hgS⟩ := synth_andFinset_gen (n := n) S hS
    (fun (i : Fin n) (z : Fin n → Bool) => z i) 0 (fun i _ => Synthesis.of_mem ⟨i, rfl⟩)
  have hg' : g = andSet S := by
    funext z; rw [andSet]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact hg z)
  rw [hg'] at hgS
  simpa using hgS

theorem threshold_j_synthesis {n j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ n) :
    Synthesis interp (inputs n) {threshold n j}
      ((jSets n j).card * (j - 1) + ((jSets n j).card - 1)) := by
  obtain ⟨g, hg, hgS⟩ := synth_orFinset_gen (n := n) (jSets n j) (jSets_nonempty hj)
    (fun S => andSet S) (j - 1) (fun S hS => by
      rw [mem_jSets] at hS
      have hSne : S.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro h; rw [h] at hS; simp at hS; omega
      have hh := andSet_synthesis (n := n) S hSne
      rwa [hS] at hh)
  have hg' : g = threshold n j := by
    funext z
    rw [threshold]
    apply Bool.eq_iff_iff.mpr
    rw [hg z]
    show (∃ S ∈ jSets n j, andSet S z = true) ↔ decide (j ≤ (Finset.univ.filter (fun i : Fin n => z i = true)).card) = true
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨S, hS, hzS⟩
      rw [mem_jSets] at hS
      unfold andSet at hzS
      rw [decide_eq_true_eq] at hzS
      have hsub : S ⊆ Finset.univ.filter (fun i : Fin n => z i = true) := by
        intro i hi; simpa using hzS i hi
      calc j = S.card := hS.symm
        _ ≤ _ := Finset.card_le_card hsub
    · intro hw
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hw
      refine ⟨S, by simp [hScard], ?_⟩
      unfold andSet; rw [decide_eq_true_eq]; intro i hi
      simpa using (hSsub hi)
  rw [hg'] at hgS
  exact hgS

/-- Cost bound: the DNF for `T_n^j` costs at most `2^n * j`. -/
theorem threshold_j_synthesis_le {n j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ n) :
    Synthesis interp (inputs n) {threshold n j} (2 ^ n * j) := by
  refine (threshold_j_synthesis hj1 hj).mono (Set.Subset.refl _) (Set.Subset.refl _) ?_
  have h1 : (jSets n j).card ≤ 2 ^ n := jSets_card_le n j
  have h2 : (jSets n j).card - 1 ≤ 2 ^ n := by omega
  calc (jSets n j).card * (j - 1) + ((jSets n j).card - 1)
      ≤ 2 ^ n * (j - 1) + 2 ^ n := by
        apply Nat.add_le_add
        · exact Nat.mul_le_mul_right _ h1
        · exact h2
    _ = 2 ^ n * j := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]


/-- `opThreshold n k` is synthesizable: output `jj` is `threshold n (jj.val+1)`. -/
theorem opThreshold_synthesis {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Synthesis interp (inputs n)
      (Set.range (fun (jj : Fin k) (x : Fin n → Bool) => opThreshold n k x jj))
      (∑ jj : Fin k, 2 ^ n * (jj.val + 1)) := by
  classical
  apply Synthesis.family (f := fun (jj : Fin k) (x : Fin n → Bool) => opThreshold n k x jj)
    (cost := fun jj => 2 ^ n * (jj.val + 1))
  intro jj
  have hj1 : 1 ≤ jj.val + 1 := by omega
  have hjn : jj.val + 1 ≤ n := by have := jj.isLt; omega
  have hfun : (fun (x : Fin n → Bool) => opThreshold n k x jj)
      = threshold n (jj.val + 1) := by
    funext x; rfl
  rw [hfun]
  exact threshold_j_synthesis_le hj1 hjn

/-- With `n` inputs, `S_n^k` (for `1 ≤ k ≤ n`) costs at most `n * 2^n * k` gates. -/
theorem opComplexity_base_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    opComplexity n k ≤ ((n * 2 ^ n * k : ℕ) : ℕ∞) := by
  have hsyn := opThreshold_synthesis (n := n) (k := k) hk hkn
  have hsum : (∑ jj : Fin k, 2 ^ n * (jj.val + 1)) ≤ n * 2 ^ n * k := by
    have hb : ∀ jj : Fin k, 2 ^ n * (jj.val + 1) ≤ 2 ^ n * n := by
      intro jj
      apply Nat.mul_le_mul_left
      have : jj.val + 1 ≤ n := by have := jj.isLt; omega
      omega
    calc (∑ jj : Fin k, 2 ^ n * (jj.val + 1))
        ≤ ∑ _ : Fin k, 2 ^ n * n := Finset.sum_le_sum (fun jj _ => hb jj)
      _ = k * (2 ^ n * n) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = n * 2 ^ n * k := by ring
  have hmono := hsyn.mono (Set.Subset.refl _) (Set.Subset.refl _) hsum
  obtain ⟨c, hc, hsize⟩ := Synthesis.exists_circuit_outputs hmono
  have hcomp : c.Computes interp (opThreshold n k) := hc
  calc opComplexity n k = ecomplexity interp (opThreshold n k) := rfl
    _ ≤ ↑c.size := ecomplexity_le_of_computes c hcomp
    _ ≤ ↑(n * 2 ^ n * k) := by exact_mod_cast hsize

/-- **Discharge of `hbase`.**  With `b k = 2 * k * k * 4 ^ k`, the base-regime hypothesis of
Theorem 1 holds: `C(S_m^k) ≤ b k` whenever `k ≤ m ≤ 2k`. -/
theorem hbase_concrete :
    ∀ m k : ℕ, k ≤ m → m ≤ 2 * k →
      opComplexity m k ≤ (((2 * k * k * 4 ^ k : ℕ)) : ℕ∞) := by
  intro m k hkm hmk
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    have hz : opComplexity m 0 = 0 := by
      rw [opComplexity]
      refine le_antisymm ?_ (bot_le)
      have hcomp : (Circuit.wiring signature (Fin.elim0 : Fin 0 → Fin m)).Computes interp
          (opThreshold m 0) := by
        have hw := Circuit.wiring_computes (σ := signature) (U := Bool)
          (select := (Fin.elim0 : Fin 0 → Fin m)) (interpretation := interp)
        intro x
        funext j
        exact Fin.elim0 j
      have hle := ecomplexity_le_of_computes _ hcomp
      have hs : (Circuit.wiring signature (Fin.elim0 : Fin 0 → Fin m)).size = 0 := rfl
      rw [hs] at hle
      simpa using hle
    rw [hz]
    simp
  · have hbase := opComplexity_base_bound (n := m) (k := k) hk hkm
    refine hbase.trans ?_
    apply Nat.cast_le.mpr
    have h2m : 2 ^ (m - k) ≤ 2 ^ k := by
      apply Nat.pow_le_pow_right (by norm_num); omega
    have hmul : m * 2 ^ m * k ≤ (2 * k) * 2 ^ (2 * k) * k := by
      refine Nat.mul_le_mul (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by norm_num) hmk)) le_rfl
      omega
    have hpow : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    calc m * 2 ^ m * k ≤ (2 * k) * 2 ^ (2 * k) * k := hmul
      _ = 2 * k * k * 4 ^ k := by rw [hpow]; ring

end ThreshMon

open Cslib.Circuits
namespace ThreshMon
variable {n : ℕ}
theorem numRows_sqrt_le (n : ℕ) : numRows n (n.sqrt + 1) ≤ n.sqrt + 1 := by
  have hs : 0 < n.sqrt + 1 := Nat.succ_pos _
  unfold numRows; rw [Nat.div_le_iff_le_mul hs]
  have h : n + 1 ≤ (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
  have e : (n + (n.sqrt + 1) - 1) = n + n.sqrt := by omega
  rw [e]
  have h2 : (n.sqrt+1)*(n.sqrt+1) + (n.sqrt+1) - 1 = (n.sqrt+1)*(n.sqrt+1) + n.sqrt := by omega
  rw [h2]; omega
theorem sqrt_succ_lt (n : ℕ) (hn : 4 ≤ n) : n.sqrt + 2 ≤ n := by
  have hs2 : 2 ≤ n.sqrt := by rw [Nat.le_sqrt]; omega
  have hs : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
  have h2s : 2 * n.sqrt ≤ n.sqrt * n.sqrt := by nlinarith
  nlinarith
theorem numRows_mul_le_self (n q : ℕ) : numRows n q * q ≤ n + q - 1 := by
  unfold numRows
  calc (n + q - 1) / q * q ≤ n + q - 1 := Nat.div_mul_le_self _ _

theorem threshold_two_complexity_le_sqrt (n : ℕ) (hn : 4 ≤ n) :
    complexity (threshold n 2) ≤ (2 * n + 14 * n.sqrt + 40 : ℕ) := by
  set q := n.sqrt + 1 with hqdef
  have hq : 0 < q := by omega
  have hq1n : q + 1 ≤ n := by rw [hqdef]; have := sqrt_succ_lt n hn; omega
  have hqn : q ≤ n := by omega
  have hp_le : numRows n q ≤ n.sqrt + 1 := by rw [hqdef]; exact numRows_sqrt_le n
  have h2s : 2 ≤ n.sqrt := by rw [Nat.le_sqrt]; omega
  have hq2 : 2 ≤ q := by rw [hqdef]; omega
  have hp2 : 2 ≤ numRows n q := by
    have h2q : 2 * q ≤ n + q - 1 := by
      have := hq1n
      omega
    unfold numRows
    rw [Nat.le_div_iff_mul_le hq]
    exact h2q
  have hgrid := threshold_two_complexity_le_grid (n := n) q hq hqn
  have hp_cost : ecomplexity interp (single (threshold (numRows n q) 2)) ≤ (3 * numRows n q - 4 : ℕ) := by
    rw [show ecomplexity interp (single (threshold (numRows n q) 2)) = complexity (threshold (numRows n q) 2) from rfl]
    exact threshold_two_complexity_le hp2
  have hq_cost : ecomplexity interp (single (threshold q 2)) ≤ (3 * q - 4 : ℕ) := by
    rw [show ecomplexity interp (single (threshold q 2)) = complexity (threshold q 2) from rfl]
    exact threshold_two_complexity_le hq2
  have hpq : numRows n q * q ≤ n + q - 1 := numRows_mul_le_self n q
  have hp_ub : numRows n q ≤ n.sqrt + 1 := hp_le
  have hnum : numRows n q*(q-1)+q*(numRows n q-1)+(3*numRows n q-4)+(3*q-4)+1 ≤ 2*n+14*n.sqrt+40 := by
    have h1 : numRows n q*(q-1) ≤ numRows n q*q := Nat.mul_le_mul_left _ (by omega)
    have h2 : q*(numRows n q-1) ≤ q*numRows n q := Nat.mul_le_mul_left _ (by omega)
    have hc : q*numRows n q = numRows n q*q := Nat.mul_comm _ _
    have hp3 : 3*numRows n q ≤ 3*n.sqrt + 3 := by omega
    have hq3 : 3*q - 4 ≤ 3*n.sqrt + 3 := by omega
    have hpq' : numRows n q*q ≤ n + n.sqrt := by omega
    have hsum : numRows n q*(q-1)+q*(numRows n q-1) ≤ 2*(n+n.sqrt) := by omega
    have hsum2 : (3*numRows n q-4)+(3*q-4)+1 ≤ 6*n.sqrt+7 := by omega
    omega
  refine hgrid.trans ?_
  calc (↑(numRows n q * (q - 1) + q * (numRows n q - 1)) : ℕ∞) +
      (ecomplexity interp (single (threshold (numRows n q) 2)) + ecomplexity interp (single (threshold q 2)) + 1)
      ≤ (↑(numRows n q * (q - 1) + q * (numRows n q - 1)) : ℕ∞) +
        (↑(3*numRows n q-4) + ↑(3*q-4) + 1) := by gcongr
    _ = ↑(numRows n q * (q - 1) + q * (numRows n q - 1) + ((3*numRows n q-4)+(3*q-4)+1)) := by push_cast; ring
    _ ≤ ↑(2 * n + 14 * n.sqrt + 40) := by
        have hnum2 : numRows n q * (q - 1) + q * (numRows n q - 1)
            + (3 * numRows n q - 4 + (3 * q - 4) + 1) ≤ 2 * n + 14 * n.sqrt + 40 := by omega
        exact_mod_cast hnum2
end ThreshMon



/-!
# Integer square-root gap lemmas

Auxiliary arithmetic for Sergeev's Theorem 1.  The induction step replaces `n` by `⌈n/2⌉`
and `⌊n/2⌋`; the `√n` potential therefore decreases by
`d = √n - √⌈n/2⌉`, and we need this drop to dominate `√⌊n/2⌋`.  The key fact is that
`√⌈n/2⌉ < √n` strictly for `n ≥ 9` (so the integer gap `d` is at least `1`), together with the
quantitative bound `4·d ≥ √⌊n/2⌋`.

## Main results

* `ThreshMon.half_succ_lt_sq`: `⌈n/2⌉ < √n²` for `n ≥ 9`.
* `ThreshMon.sqrt_gap_ge_one`: `1 ≤ √n - √⌈n/2⌉` for `n ≥ 9`.
* `ThreshMon.sqrt_gap_four_mul`: `4 * (√n - √⌈n/2⌉) ≥ √⌊n/2⌋` for `n ≥ 9`.
-/

namespace ThreshMon

/-- `⌈n/2⌉ < √n · √n` for `n ≥ 9`. -/
theorem half_succ_lt_sq (n : ℕ) (hn : 9 ≤ n) : (n+1)/2 < n.sqrt * n.sqrt := by
  have hs : 3 ≤ n.sqrt := by rw [Nat.le_sqrt]; omega
  have hsq : 2 * n.sqrt + 1 < n.sqrt * n.sqrt := by nlinarith [hs]
  have hlt : n < n.sqrt * n.sqrt + 2 * n.sqrt + 1 := by
    have h := Nat.lt_succ_sqrt n
    have e : (n.sqrt + 1) * (n.sqrt + 1) = n.sqrt * n.sqrt + 2 * n.sqrt + 1 := by ring
    rw [e] at h; exact h
  have hd : 2 * ((n+1)/2) ≤ n + 1 := by have := Nat.div_mul_le_self (n+1) 2; omega
  omega

/-- Integer sqrt gap is positive for `n ≥ 9`. -/
theorem sqrt_gap_ge_one (n : ℕ) (hn : 9 ≤ n) : 1 ≤ n.sqrt - ((n+1)/2).sqrt := by
  have hmono : ((n+1)/2).sqrt ≤ n.sqrt := Nat.sqrt_le_sqrt (by omega)
  have hlt : ((n+1)/2).sqrt < n.sqrt := by
    rw [Nat.sqrt_lt]
    exact half_succ_lt_sq n hn
  omega

end ThreshMon

namespace ThreshMon

/-- The quantitative gap: `4·(√n - √⌈n/2⌉) ≥ √⌊n/2⌋` for `n ≥ 9`.  Proved by splitting into
`n ≤ 49`, `50 ≤ n ≤ 63`, `64 ≤ n ≤ 85`, where coarse root bounds suffice, and `n ≥ 86`, a
squared comparison. -/
theorem sqrt_gap_four_mul (n : ℕ) (hn : 9 ≤ n) : 4 * (n.sqrt - ((n+1)/2).sqrt) ≥ (n/2).sqrt := by
  have hmono : ((n+1)/2).sqrt ≤ n.sqrt := Nat.sqrt_le_sqrt (by omega)
  rcases Nat.lt_or_ge n 50 with h | h
  · have hf : (n/2).sqrt ≤ 4 := by
      rw [show (n/2).sqrt ≤ 4 ↔ (n/2).sqrt < 5 by omega, Nat.sqrt_lt]; omega
    have hd : 1 ≤ n.sqrt - ((n+1)/2).sqrt := sqrt_gap_ge_one n hn
    omega
  · rcases Nat.lt_or_ge n 64 with h2 | h2
    · -- 50 ≤ n ≤ 63: d ≥ 2, f ≤ 5
      have ha : 7 ≤ n.sqrt := by rw [Nat.le_sqrt]; omega
      have hmid : ((n+1)/2).sqrt ≤ 5 := by
        rw [show ((n+1)/2).sqrt ≤ 5 ↔ ((n+1)/2).sqrt < 6 by omega, Nat.sqrt_lt]; omega
      have hf : (n/2).sqrt ≤ 5 := by
        rw [show (n/2).sqrt ≤ 5 ↔ (n/2).sqrt < 6 by omega, Nat.sqrt_lt]; omega
      omega
    · rcases Nat.lt_or_ge n 86 with h3 | h3
      · -- 64 ≤ n ≤ 85: d ≥ 2, f ≤ 6
        have ha : 8 ≤ n.sqrt := by rw [Nat.le_sqrt]; omega
        have hmid : ((n+1)/2).sqrt ≤ 6 := by
          rw [show ((n+1)/2).sqrt ≤ 6 ↔ ((n+1)/2).sqrt < 7 by omega, Nat.sqrt_lt]; omega
        have hf : (n/2).sqrt ≤ 6 := by
          rw [show (n/2).sqrt ≤ 6 ↔ (n/2).sqrt < 7 by omega, Nat.sqrt_lt]; omega
        omega
      · -- n ≥ 86
        have ha2 : n + 1 ≤ n.sqrt * n.sqrt + 2 * n.sqrt + 1 := by
          have hh := Nat.lt_succ_sqrt n
          have e : (n.sqrt+1)*(n.sqrt+1) = n.sqrt*n.sqrt + 2*n.sqrt + 1 := by ring
          rw [e] at hh; omega
        have hs : 9 ≤ n.sqrt := by rw [Nat.le_sqrt]; omega
        have hb : ((n+1)/2).sqrt * ((n+1)/2).sqrt ≤ (n+1)/2 := by
          simpa [Nat.pow_two] using Nat.sqrt_le' _
        have hceil : 2 * ((n+1)/2) ≤ n+1 := by have := Nat.div_mul_le_self (n+1) 2; omega
        have hkey : 16 * (n.sqrt * n.sqrt) ≥ 25 * (((n+1)/2).sqrt * ((n+1)/2).sqrt) := by
          nlinarith [ha2, hs, hb, hceil]
        have h4a : 4 * n.sqrt ≥ 5 * ((n+1)/2).sqrt := by
          have hsq : (5 * ((n+1)/2).sqrt)^2 ≤ (4 * n.sqrt)^2 := by nlinarith [hkey]
          nlinarith [hsq, Nat.zero_le n.sqrt, Nat.zero_le ((n+1)/2).sqrt]
        have hfr : (n/2).sqrt ≤ ((n+1)/2).sqrt := Nat.sqrt_le_sqrt (by omega)
        omega

end ThreshMon


namespace ThreshMon
open Cslib.Circuits

/-- The `S_2^n` operator is the pair of `T_n^1` and `T_n^2`. -/
theorem opThreshold_two_eq (n : ℕ) (x : Fin n → Bool) :
    opThreshold n 2 x = Fin.append (fun _ : Fin 1 => threshold n 1 x) (fun _ : Fin 1 => threshold n 2 x) := by
  funext j
  have hj : j = 0 ∨ j = 1 := by
    match j with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  rcases hj with rfl | rfl
  · rw [show (0 : Fin (1+1)) = Fin.castAdd 1 (0:Fin 1) from rfl, Fin.append_left]
    rfl
  · rw [show (1 : Fin (1+1)) = Fin.natAdd 1 (0:Fin 1) from rfl, Fin.append_right]
    rfl

theorem opComplexity_two_le (n : ℕ) :
    opComplexity n 2 ≤ complexity (threshold n 1) + complexity (threshold n 2) := by
  unfold opComplexity complexity
  have heq : opThreshold n 2 = (fun x => Fin.append (fun _ : Fin 1 => threshold n 1 x) (fun _ : Fin 1 => threshold n 2 x)) := by
    funext x; exact opThreshold_two_eq n x
  rw [heq]
  have h := ecomplexity_append_le (I := interp)
    (f := single (threshold n 1)) (g := single (threshold n 2))
  convert h using 2 <;> funext x i <;> rfl

/-- Concrete bound for the threshold-2 operator: `C(S_2^n) ≤ 3n + 14√n + 39`. -/
theorem opComplexity_two_le_concrete (n : ℕ) (hn : 4 ≤ n) :
    opComplexity n 2 ≤ ((3*n + 14*n.sqrt + 39 : ℕ) : ℕ∞) := by
  have h1 : complexity (threshold n 1) ≤ ((n - 1 : ℕ) : ℕ∞) :=
    threshold_one_complexity_le (by omega)
  have h2 : complexity (threshold n 2) ≤ ((2*n + 14*n.sqrt + 40 : ℕ) : ℕ∞) :=
    threshold_two_complexity_le_sqrt n hn
  refine (opComplexity_two_le n).trans ?_
  calc complexity (threshold n 1) + complexity (threshold n 2)
      ≤ ((n-1 : ℕ) : ℕ∞) + ((2*n + 14*n.sqrt + 40 : ℕ) : ℕ∞) := add_le_add h1 h2
    _ = ((3*n + 14*n.sqrt + 39 : ℕ) : ℕ∞) := by
        rw [← Nat.cast_add]; congr 1; omega

end ThreshMon


/-!
# A `2n + O(√n)` circuit for the operator `S_2^n`

The tight bound for the threshold-two operator `S_2^n = (T_n^1, T_n^2)` improves
`3n + O(√n)` (`opComplexity_two_le_concrete` below) to `2n + O(√n)`: take the grid
circuit for `T_n^2` and observe that the disjunction of the row disjunctions already computes
`T_n^1`, so the two outputs can be produced by a *shared* circuit at the price of essentially the
grid overhead.

Concretely, using the grid decomposition of `ThreshMon/Basic.lean` with `p = ⌈n/q⌉` rows and `q`
columns, the shared circuit computes:

* the `p` row disjunctions and the `q` column disjunctions (`2n` gates up to lower order, as in
  the `T_n^2` bound);
* output `0` is `T_p^1(rowOr)` — but `T_p^1(rowOr) = T_n^1`, so this costs only `p - 1` gates and
  is *already available* from the grid vector;
* output `1` is `T_p^2(rowOr) ∨ T_q^2(colOr)`, the `T_n^2` grid factorisation.

Choosing `q = ⌊√n⌋ + 1` (so `p ≤ q ≤ √n + 1`) gives a total `≤ 2n + 7√n` gate bound.

## Main results

* `ThreshMon.s2Outer_gridVec`: the shared outer function computes `S_2^n`.
* `ThreshMon.opComplexity_two_grid`: `C(S_2^n) ≤ (grid cost) + C(T_p^1) + C(T_p^2) + C(T_q^2) + 1`.
* `ThreshMon.opComplexity_two_le_sqrt`: `C(S_2^n) ≤ 2n + 7√n` for `n ≥ 4`.
-/

namespace ThreshMon

open Cslib.Circuits

variable {n : ℕ}

/-! ### The semantic identity: `T_n^1` is the disjunction of the rows -/

/-- The disjunction of the row disjunctions is the disjunction of all variables. -/
theorem threshold_one_eq_rowOr_threshold_one (q : ℕ) (hq : 0 < q) (x : Fin n → Bool) :
    threshold n 1 x = threshold (numRows n q) 1 (rowOr (n := n) q hq x) := by
  rw [threshold_one_eq_orFinset, threshold_one_eq_orFinset]
  apply Bool.decide_congr
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨rowOf (n := n) q hq k, by rw [rowOr_eq_true_iff]; exact ⟨k, rfl, hk⟩⟩
  · rintro ⟨r, hr⟩
    rw [rowOr_eq_true_iff] at hr
    obtain ⟨k, _, hk⟩ := hr
    exact ⟨k, hk⟩

/-! ### The shared outer function and its semantics -/

/-- The outer function for the `S_2^n` grid: outputs `T_p^1(rowOr)` and `T_p^2(rowOr) ∨ T_q^2(colOr)`. -/
def s2Outer (q : ℕ) (y : Fin (numRows n q + q) → Bool) : Fin 2 → Bool :=
  Fin.append (fun _ : Fin 1 => threshold (numRows n q) 1 (fun r => y (Fin.castAdd q r)))
             (fun _ : Fin 1 =>
               (threshold (numRows n q) 2 (fun r => y (Fin.castAdd q r)) ||
                threshold q 2 (fun c => y (Fin.natAdd (numRows n q) c))))

/-- The shared grid circuit computes `S_2^n`. -/
theorem s2Outer_gridVec (q : ℕ) (hq : 0 < q) (x : Fin n → Bool) :
    s2Outer (n := n) q (gridVec (n := n) q hq x) = opThreshold n 2 x := by
  funext j
  have hj : j = 0 ∨ j = 1 := by
    match j with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  rcases hj with rfl | rfl
  · unfold s2Outer
    rw [show (0 : Fin 2) = Fin.castAdd 1 (0:Fin 1) from rfl, Fin.append_left]
    show threshold (numRows n q) 1 (fun r => gridVec (n:=n) q hq x (Fin.castAdd q r)) = _
    rw [show (fun r => gridVec (n:=n) q hq x (Fin.castAdd q r)) = rowOr (n:=n) q hq x from by
      funext r; simp [gridVec]]
    rw [← threshold_one_eq_rowOr_threshold_one]
    show threshold n 1 x = opThreshold n 2 x 0
    rw [opThreshold, threshold]; rfl
  · unfold s2Outer
    rw [show (1 : Fin 2) = Fin.natAdd 1 (0:Fin 1) from rfl, Fin.append_right]
    show _ = opThreshold n 2 x 1
    rw [opThreshold]
    rw [show (fun r => gridVec (n:=n) q hq x (Fin.castAdd q r)) = rowOr (n:=n) q hq x from by
      funext r; simp [gridVec]]
    rw [show (fun c => gridVec (n:=n) q hq x (Fin.natAdd (numRows n q) c)) = colOr (n:=n) q hq x from by
      funext c; simp [gridVec]]
    rw [← threshold_two_factor (n:=n) q hq x]
    rw [threshold]
    rfl

/-! ### Complexity of the projection helpers -/

/-- Restricting to the row block and applying a single-output function is no harder than the
function itself. -/
theorem rowSel_single_ecomplexity (q : ℕ) (f : (Fin (numRows n q) → Bool) → Bool) :
    ecomplexity interp (fun y : Fin (numRows n q + q) → Bool =>
        fun _ : Fin 1 => f (fun r => y (Fin.castAdd q r))) ≤ ecomplexity interp (single f) := by
  have hcomp := ecomplexity_comp_le (I := interp)
    (f := fun y : Fin (numRows n q + q) → Bool => fun r : Fin (numRows n q) => y (Fin.castAdd q r))
    (g := single f)
  have hf : ecomplexity interp (fun y : Fin (numRows n q + q) → Bool => fun r : Fin (numRows n q) => y (Fin.castAdd q r)) = 0 := by
    have h := ecomplexity_wiring (I := interp) (select := fun r : Fin (numRows n q) => Fin.castAdd q r)
    convert h using 2; funext y r; rfl
  rw [hf, zero_add] at hcomp
  have e : (fun y : Fin (numRows n q + q) → Bool => fun _ : Fin 1 => f (fun r => y (Fin.castAdd q r)))
      = single f ∘ (fun y : Fin (numRows n q + q) → Bool => fun r => y (Fin.castAdd q r)) := by
    funext y i; simp [single]
  rw [e]; exact hcomp

/-- Restricting to the column block is no harder than the function itself. -/
theorem colSel_single_ecomplexity (q : ℕ) (f : (Fin q → Bool) → Bool) :
    ecomplexity interp (fun y : Fin (numRows n q + q) → Bool =>
        fun _ : Fin 1 => f (fun c => y (Fin.natAdd (numRows n q) c))) ≤ ecomplexity interp (single f) := by
  have hcomp := ecomplexity_comp_le (I := interp)
    (f := fun y : Fin (numRows n q + q) → Bool => fun c : Fin q => y (Fin.natAdd (numRows n q) c))
    (g := single f)
  have hf : ecomplexity interp (fun y : Fin (numRows n q + q) → Bool => fun c : Fin q => y (Fin.natAdd (numRows n q) c)) = 0 := by
    have h := ecomplexity_wiring (I := interp) (select := fun c : Fin q => Fin.natAdd (numRows n q) c)
    convert h using 2; funext y c; rfl
  rw [hf, zero_add] at hcomp
  have e : (fun y : Fin (numRows n q + q) → Bool => fun _ : Fin 1 => f (fun c => y (Fin.natAdd (numRows n q) c)))
      = single f ∘ (fun y : Fin (numRows n q + q) → Bool => fun c => y (Fin.natAdd (numRows n q) c)) := by
    funext y i; simp [single]
  rw [e]; exact hcomp

/-- The intermediate two-output vector of the row and column threshold-two values. -/
def s2Mid (q : ℕ) (y : Fin (numRows n q + q) → Bool) : Fin 2 → Bool :=
  Fin.append (fun _ : Fin 1 => threshold (numRows n q) 2 (fun r => y (Fin.castAdd q r)))
             (fun _ : Fin 1 => threshold q 2 (fun c => y (Fin.natAdd (numRows n q) c)))

theorem s2Mid_ecomplexity (q : ℕ) :
    ecomplexity interp (s2Mid (n := n) q) ≤
      ecomplexity interp (single (threshold (numRows n q) 2)) +
      ecomplexity interp (single (threshold q 2)) := by
  have h := ecomplexity_append_le (I := interp)
    (f := fun y : Fin (numRows n q + q) → Bool => fun _ : Fin 1 => threshold (numRows n q) 2 (fun r => y (Fin.castAdd q r)))
    (g := fun y : Fin (numRows n q + q) → Bool => fun _ : Fin 1 => threshold q 2 (fun c => y (Fin.natAdd (numRows n q) c)))
  exact h.trans (add_le_add (rowSel_single_ecomplexity q _) (colSel_single_ecomplexity q _))

theorem s2Or_ecomplexity :
    ecomplexity interp (single (fun z : Fin 2 → Bool => z 0 || z 1)) ≤ 1 := by
  have hsyn : Synthesis interp (inputs 2) {fun z : Fin 2 → Bool => z 0 || z 1} 1 := by
    have h0 : Synthesis interp (inputs 2) {fun z : Fin 2 → Bool => z 0} 0 := Synthesis.of_mem ⟨0, rfl⟩
    have h1 : Synthesis interp (inputs 2) {fun z : Fin 2 → Bool => z 1} 0 := Synthesis.of_mem ⟨1, rfl⟩
    exact synthesis_or h0 h1
  obtain ⟨c, hc, hsize⟩ := Synthesis.exists_circuit hsyn
  exact (ecomplexity_le_of_computes c hc).trans (by exact_mod_cast hsize)

/-- Complexity of the shared outer function: essentially `C(T_p^1) + C(T_p^2) + C(T_q^2) + 1`. -/
theorem s2Outer_ecomplexity (q : ℕ) :
    ecomplexity interp (s2Outer (n := n) q) ≤
      ecomplexity interp (single (threshold (numRows n q) 1)) +
      (ecomplexity interp (single (threshold (numRows n q) 2)) +
       ecomplexity interp (single (threshold q 2)) + 1) := by
  have hB : ecomplexity interp
      (single (fun y : Fin (numRows n q + q) → Bool =>
        threshold (numRows n q) 2 (fun r => y (Fin.castAdd q r)) ||
        threshold q 2 (fun c => y (Fin.natAdd (numRows n q) c))))
      ≤ (ecomplexity interp (single (threshold (numRows n q) 2)) +
         ecomplexity interp (single (threshold q 2))) + 1 := by
    have hcomp := ecomplexity_comp_le (I := interp)
      (f := s2Mid (n := n) q) (g := single (fun z : Fin 2 → Bool => z 0 || z 1))
    have e : (single (fun z : Fin 2 → Bool => z 0 || z 1)) ∘ (s2Mid (n := n) q)
        = single (fun y : Fin (numRows n q + q) → Bool =>
            threshold (numRows n q) 2 (fun r => y (Fin.castAdd q r)) ||
            threshold q 2 (fun c => y (Fin.natAdd (numRows n q) c))) := by
      funext y i
      simp only [Function.comp_apply, single_apply, s2Mid]
      show ((fun z : Fin (1+1) → Bool => z 0 || z 1)
        (Fin.append (fun x => threshold (numRows n q) 2 fun r => y (Fin.castAdd q r))
          (fun x => threshold q 2 fun c => y (Fin.natAdd (numRows n q) c)))) = _
      show ((Fin.append (fun x => threshold (numRows n q) 2 fun r => y (Fin.castAdd q r))
          (fun x => threshold q 2 fun c => y (Fin.natAdd (numRows n q) c)) (0:Fin (1+1))) ||
        (Fin.append (fun x => threshold (numRows n q) 2 fun r => y (Fin.castAdd q r))
          (fun x => threshold q 2 fun c => y (Fin.natAdd (numRows n q) c)) (1:Fin (1+1)))) = _
      rw [show (0:Fin 2) = Fin.castAdd 1 (0:Fin 1) from rfl, Fin.append_left,
          show (1:Fin 2) = Fin.natAdd 1 (0:Fin 1) from rfl, Fin.append_right]
    rw [e] at hcomp
    exact hcomp.trans (add_le_add (s2Mid_ecomplexity q) s2Or_ecomplexity)
  have hApp := ecomplexity_append_le (I := interp)
    (f := fun y : Fin (numRows n q + q) → Bool =>
      fun _ : Fin 1 => threshold (numRows n q) 1 (fun r => y (Fin.castAdd q r)))
    (g := fun y : Fin (numRows n q + q) → Bool =>
      fun _ : Fin 1 =>
        (threshold (numRows n q) 2 (fun r => y (Fin.castAdd q r)) ||
         threshold q 2 (fun c => y (Fin.natAdd (numRows n q) c))))
  have eappend : s2Outer (n := n) q = (fun y : Fin (numRows n q + q) → Bool =>
      Fin.append (fun _ : Fin 1 => threshold (numRows n q) 1 (fun r => y (Fin.castAdd q r)))
                 (fun _ : Fin 1 =>
                   (threshold (numRows n q) 2 (fun r => y (Fin.castAdd q r)) ||
                    threshold q 2 (fun c => y (Fin.natAdd (numRows n q) c))))) := rfl
  rw [eappend]
  refine hApp.trans ?_
  exact add_le_add (rowSel_single_ecomplexity q _) hB

/-! ### The grid bound and the concrete constant -/

/-- The shared-grid bound for `S_2^n`. -/
theorem opComplexity_two_grid (q : ℕ) (hq : 0 < q) (hqn : q ≤ n) :
    opComplexity n 2 ≤
      (↑(numRows n q * (q - 1) + q * (numRows n q - 1)) : ℕ∞) +
      (ecomplexity interp (single (threshold (numRows n q) 1)) +
       (ecomplexity interp (single (threshold (numRows n q) 2)) +
        ecomplexity interp (single (threshold q 2)) + 1)) := by
  have hcomp := ecomplexity_comp_le (I := interp)
    (f := gridVec (n := n) q hq) (g := s2Outer (n := n) q)
  have e : s2Outer (n := n) q ∘ gridVec (n := n) q hq = opThreshold n 2 := by
    funext x j; exact congrFun (s2Outer_gridVec q hq x) j
  rw [e] at hcomp
  unfold opComplexity
  refine hcomp.trans ?_
  have h1 := gridVec_ecomplexity (n := n) q hq hqn
  have h2 := s2Outer_ecomplexity (n := n) q
  exact add_le_add h1 h2

/-- Pure arithmetic: the total grid cost is at most `2n + 7⌊√n⌋`. -/
theorem grid_cost_arith (n p q ss : ℕ) (hpq : p * q ≤ n + q - 1) (hp : p ≤ q)
    (hq : q = ss + 1) (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) :
    p * (q - 1) + q * (p - 1) + ((p - 1) + (3 * p - 4) + (3 * q - 4) + 1) ≤ 2 * n + 7 * ss := by
  have hpge : 1 ≤ p := by omega
  have hqge : 1 ≤ q := by omega
  have hp_le_pq : p ≤ p * q := by
    calc p = p*1 := (Nat.mul_one p).symm
      _ ≤ p*q := Nat.mul_le_mul_left p hqge
  have hq_le_pq : q ≤ p * q := by
    calc q = 1*q := (one_mul q).symm
      _ ≤ p*q := Nat.mul_le_mul_right q hpge
  have hp4 : 4 ≤ 3 * p := by omega
  have hq4 : 4 ≤ 3 * q := by omega
  have h1 : p * (q - 1) + q * (p - 1) + ((p - 1) + (3 * p - 4) + (3 * q - 4) + 1) + 8 + p + q
      = 2 * (p * q) + 4 * p + 3 * q := by
    have e1 : p * (q - 1) = p * q - p := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have e2 : q * (p - 1) = q * p - q := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have s1 : p * q - p + p = p * q := Nat.sub_add_cancel hp_le_pq
    have s2 : q * p - q + q = q * p := Nat.sub_add_cancel (by rw [Nat.mul_comm q p]; exact hq_le_pq)
    have key : (p * q - p) + (q * p - q) + ((p - 1) + (3 * p - 4) + (3 * q - 4) + 1) + 8 + p + q
        = ((p * q - p) + p) + ((q * p - q) + q) + (4 * p + 3 * q) := by omega
    rw [e1, e2, key, s1, s2]
    have hcomm : q * p = p * q := Nat.mul_comm q p
    rw [hcomm]; ring
  have h2 : 2 * (p * q) + 4 * p + 3 * q ≤ 2 * n + 7 * ss + p + q + 8 := by omega
  omega

/-- `C(S_2^n) ≤ 2n + 7√n` for `n ≥ 4`. -/
theorem opComplexity_two_le_sqrt (n : ℕ) (hn : 4 ≤ n) :
    opComplexity n 2 ≤ ((2 * n + 7 * n.sqrt : ℕ) : ℕ∞) := by
  set q := n.sqrt + 1 with hqdef
  have hq : 0 < q := by omega
  have hqn : q ≤ n := by have := ThreshMon.sqrt_succ_lt n hn; omega
  set p := numRows n q with hpdef
  have hp_le : p ≤ q := by rw [hpdef, hqdef]; exact ThreshMon.numRows_sqrt_le n
  have hpq : p * q ≤ n + q - 1 := by rw [hpdef]; exact ThreshMon.numRows_mul_le_self n q
  have hp_ge1 : 1 ≤ p := by
    have : 0 < p := by rw [hpdef]; unfold numRows; apply Nat.div_pos <;> omega
    omega
  have hp2 : 2 ≤ p := by
    rw [hpdef]; unfold numRows; rw [Nat.le_div_iff_mul_le hq]
    have h := ThreshMon.sqrt_succ_lt n hn
    omega
  have hq2 : 2 ≤ q := by omega
  have hA : ecomplexity interp (single (threshold p 1)) ≤ ((p - 1 : ℕ) : ℕ∞) := by
    rw [show ecomplexity interp (single (threshold p 1)) = complexity (threshold p 1) from rfl]
    exact ThreshMon.threshold_one_complexity_le hp_ge1
  have hB : ecomplexity interp (single (threshold p 2)) ≤ ((3 * p - 4 : ℕ) : ℕ∞) := by
    rw [show ecomplexity interp (single (threshold p 2)) = complexity (threshold p 2) from rfl]
    exact ThreshMon.threshold_two_complexity_le hp2
  have hC : ecomplexity interp (single (threshold q 2)) ≤ ((3 * q - 4 : ℕ) : ℕ∞) := by
    rw [show ecomplexity interp (single (threshold q 2)) = complexity (threshold q 2) from rfl]
    exact ThreshMon.threshold_two_complexity_le hq2
  refine (opComplexity_two_grid (n := n) q hq hqn).trans ?_
  rw [show numRows n q = p from hpdef.symm]
  refine le_trans ?_ (Nat.cast_le.mpr (grid_cost_arith n p q n.sqrt hpq hp_le hqdef hp2 hq2))
  have hgoal : ((p * (q - 1) + q * (p - 1) + ((p - 1) + (3 * p - 4) + (3 * q - 4) + 1) : ℕ) : ℕ∞)
      = (↑(p * (q - 1) + q * (p - 1)) : ℕ∞)
        + (((p - 1 : ℕ) : ℕ∞) + (((3 * p - 4 : ℕ) : ℕ∞) + (3 * q - 4 : ℕ) + 1)) := by
    push_cast; ring
  rw [hgoal]
  refine add_le_add (le_refl _) (add_le_add hA ?_)
  exact add_le_add (add_le_add hB hC) (le_refl 1)

end ThreshMon


/-!
# Sergeev's Theorem 1: the `2 p_k n + O(√n)` bound for the operator `S_k^n`

Below we prove the *constant-`k`* part of Theorem 1 of Sergeev's paper, namely assertion (i):

  `C(S_k^n) ≤ 2·⌊log₂ k⌋·n + a_k·√n`   for `2^p ≤ k < 3·2^{p-1}`,

where `a_k` is a constant depending only on `k` (built from the paper's `a_2` and the merge cost
`b_k`, which for constant `k` is itself a constant).  We treat the `b_k` as opaque constants that
depend only on `k`, exactly as in the paper's statement ("for a constant `k`"), so the whole
estimate is an induction on `n` using the pair-splitting recursion (`opComplexity_rec`).

## Strategy

* The constants `b_k` of the paper are treated as opaque parameters, exactly as in the paper's
  statement ("for a constant `k`").  The hypothesis `hbase` records that some function `b` bounds
  `C(S_k^m)` for all `k ≤ m ≤ 2k` — this is the paper's `b_k = O(k log k)`, which for constant `k` is
  a constant depending only on `k`.  In particular `hbase` supplies the merge cost
  `C(S_k^{k+⌊k/2⌋}) ≤ b k`.
* Define the potential coefficient `Abound b k = 4·Abound b (k/2) + b k + 1` (with base `7` for
  `k ≤ 2`); `Abound` is a constant depending only on `k`.
* Prove by strong induction on `n` (with `k` fixed in regime (i), and induction on `k` in regime
  (i) which is closed under `k ↦ k/2`) that `C(S_k^n) ≤ 2·⌊log₂ k⌋·n + Abound b k·√n`.
  The step uses the recursion, the induction hypotheses for `(⌈n/2⌉, k)` and `(⌊n/2⌋, ⌊k/2⌋)`,
  and the integer-√ gap lemma `sqrt_gap_four_mul`.

## Main results

* `ThreshMon.RegimeI`: the exponent regime `2 ≤ k < 3·2^(log₂k−1)`.
* `ThreshMon.Abound`: the `√n`-coefficient constant depending only on `k`.
* `ThreshMon.step_arith`: the induction-step arithmetic.
* `ThreshMon.potBound_two`: the base case `C(S_2^n) ≤ 2n + 7√n` for `n ≥ 2`.
* `ThreshMon.theorem1_regime_i`: assertion (i) with the explicit potential function (proved for an
  arbitrary base-regime constant `b`).
* `ThreshMon.theorem1_i_unconditional`: assertion (i) with `b = baseConst`, i.e. with no hypotheses.
* `ThreshMon.theorem1_i_unconditional_paper_form`: assertion (i) as
  `∃ A_k, C(S_k^n) ≤ 2·p_k·n + A_k·√n`.
-/

namespace ThreshMon

open Cslib.Circuits

/-! ### The potential coefficient `Abound` -/

/-- The `√n`-coefficient constant, depending only on `k` through `b`.  It satisfies
`Abound b k = 4·Abound b (k/2) + b k + 1` for `k > 2`, with base value `7` for `k ≤ 2`. -/
def Abound (b : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k ≤ 2 then 7 else 4 * Abound b (k / 2) + b k + 1
termination_by k
decreasing_by omega

theorem Abound_of_le_two (b : ℕ → ℕ) {k : ℕ} (h : k ≤ 2) : Abound b k = 7 := by
  rw [Abound, if_pos h]

theorem Abound_of_gt_two (b : ℕ → ℕ) {k : ℕ} (h : 3 ≤ k) :
    Abound b k = 4 * Abound b (k/2) + b k + 1 := by
  rw [Abound, if_neg (by omega)]

/-- The exponent regime of assertion (i): `2 ≤ k < 3·2^(log₂ k − 1)`. -/
def RegimeI (k : ℕ) : Prop := 2 ≤ k ∧ k < 3 * 2 ^ (Nat.log2 k - 1)

end ThreshMon

namespace ThreshMon

theorem Abound_ge_b (b : ℕ → ℕ) {k : ℕ} (hk : 3 ≤ k) : b k ≤ Abound b k := by
  rw [Abound_of_gt_two b hk]; omega

theorem Abound_pos (b : ℕ → ℕ) (k : ℕ) : 0 < Abound b k := by
  rcases Nat.lt_or_ge k 3 with h | h
  · rw [Abound_of_le_two b (by omega)]; norm_num
  · rw [Abound_of_gt_two b h]; omega

/-! ### The induction-step arithmetic -/



/-- The inequality driving the induction: with `A = 4A' + b + 1`, substituting the bounds for
`⌈n/2⌉` (coefficient `A`) and `⌊n/2⌋` (coefficient `A'` and log `p−1`) closes using the `√n`
gap. -/
theorem step_arith (n k A A' Bk : ℕ) (hk : 2 ≤ k) (hA : A = 4 * A' + Bk + 1)
    (hgap : 4 * (n.sqrt - ((n+1)/2).sqrt) ≥ (n/2).sqrt)
    (hd1 : 1 ≤ n.sqrt - ((n+1)/2).sqrt) :
    2*(n/2) + (2 * Nat.log2 k * ((n+1)/2) + A * ((n+1)/2).sqrt)
      + (2 * Nat.log2 (k/2) * (n/2) + A' * (n/2).sqrt) + Bk
    ≤ 2 * Nat.log2 k * n + A * n.sqrt := by
  have hL : Nat.log2 (k/2) + 1 = Nat.log2 k := ThreshMon.log2_half_succ k hk
  set L := Nat.log2 k with hLdef
  set cu := ((n+1)/2).sqrt with hcudef
  set fl := (n/2).sqrt with hfldef
  set au := n.sqrt with haudef
  set d := au - cu with hddef
  have hcud : cu ≤ au := Nat.sqrt_le_sqrt (by omega)
  have hauc : au = cu + d := by omega
  have hgap' : 4 * d ≥ fl := by omega
  have hdpos : 1 ≤ d := by omega
  have hLge : 1 ≤ L := by
    rw [hLdef, Nat.log2_eq_log_two]
    rw [Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega : k ≠ 0)]
    simpa using hk
  have hlog2eq : Nat.log2 (k/2) = L - 1 := by omega
  rw [hlog2eq]
  have key : A' * fl + Bk ≤ A * d := by
    rw [hA]
    nlinarith [hgap', hdpos, Nat.zero_le A', Nat.zero_le Bk, Nat.zero_le fl, Nat.zero_le d]
  have hsub : 2 * (L - 1) = 2 * L - 2 := by omega
  rw [hsub]
  have h1 : 2*(n/2) + (2 * L - 2) * (n/2) = 2 * L * (n/2) := by
    rw [Nat.sub_mul]
    have hle : 2 * (n/2) ≤ 2 * L * (n/2) := by
      apply Nat.mul_le_mul_right; omega
    omega
  have h2 : 2 * L * ((n+1)/2) + 2 * L * (n/2) = 2 * L * n := by
    rw [← Nat.mul_add]; congr 1; omega
  have h3 : A * au = A * cu + A * d := by rw [hauc, Nat.mul_add]
  nlinarith [h1, h2, key, h3, Nat.zero_le A, Nat.zero_le L, Nat.zero_le (n/2),
    Nat.zero_le ((n+1)/2), Nat.zero_le cu, Nat.zero_le au, Nat.zero_le d]

end ThreshMon

namespace ThreshMon

theorem RegimeI.half (k : ℕ) (hk : RegimeI k) (h4 : 4 ≤ k) : RegimeI (k/2) := by
  obtain ⟨hk2, hlt⟩ := hk
  have hlog : Nat.log2 (k/2) + 1 = Nat.log2 k := ThreshMon.log2_half_succ k (by omega)
  have hL2 : 2 ≤ Nat.log2 k := by
    rw [Nat.log2_eq_log_two, Nat.le_log_iff_pow_le (by norm_num:1<2) (by omega)]; simpa using h4
  constructor
  · omega
  · have e : Nat.log2 (k/2) = Nat.log2 k - 1 := by omega
    rw [e]
    have hexp : Nat.log2 k - 1 - 1 = Nat.log2 k - 2 := by omega
    rw [hexp]
    set t := 2 ^ (Nat.log2 k - 2) with ht
    have hp : 2 ^ (Nat.log2 k - 1) = 2 * t := by
      rw [ht, show Nat.log2 k - 1 = (Nat.log2 k - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hp] at hlt
    have hd : k/2 ≤ k - 1 := by omega
    omega

/-- The potential bound we propagate: `C(S_k^n) ≤ 2·log₂k·n + A·√n`. -/
def PotBound (k A n : ℕ) : Prop :=
  opComplexity n k ≤ ((2 * Nat.log2 k * n + A * n.sqrt : ℕ) : ℕ∞)

/-- `C(S_2^n) ≤ 2n + 7√n` for all `n ≥ 2` (the `k = 2` base case of the induction). -/
theorem potBound_two (n : ℕ) (hn : 2 ≤ n) :
    opComplexity n 2 ≤ ((2 * n + 7 * n.sqrt : ℕ) : ℕ∞) := by
  rcases Nat.lt_or_ge n 4 with h | h
  · -- n = 2 or 3: use opComplexity_two_le ≤ 4n - 5 ≤ 2n + 7√n
    interval_cases n
    · have hle := opComplexity_two_le 2
      have h1 : complexity (threshold 2 1) ≤ ((2 - 1 : ℕ) : ℕ∞) := threshold_one_complexity_le (by omega)
      have h2 : complexity (threshold 2 2) ≤ ((3 * 2 - 4 : ℕ) : ℕ∞) := threshold_two_complexity_le (by omega)
      have : opComplexity 2 2 ≤ ((2 - 1 + (3 * 2 - 4) : ℕ) : ℕ∞) := by
        refine hle.trans ?_
        calc complexity (threshold 2 1) + complexity (threshold 2 2)
            ≤ ((2 - 1 : ℕ) : ℕ∞) + ((3 * 2 - 4 : ℕ) : ℕ∞) := add_le_add h1 h2
          _ = ((2 - 1 + (3 * 2 - 4) : ℕ) : ℕ∞) := by push_cast; ring
      refine this.trans ?_
      apply Nat.cast_le.mpr
      have : (2:ℕ).sqrt = 1 := Nat.sqrt_two
      rw [this]; norm_num
    · have hle := opComplexity_two_le 3
      have h1 : complexity (threshold 3 1) ≤ ((3 - 1 : ℕ) : ℕ∞) := threshold_one_complexity_le (by omega)
      have h2 : complexity (threshold 3 2) ≤ ((3 * 3 - 4 : ℕ) : ℕ∞) := threshold_two_complexity_le (by omega)
      have : opComplexity 3 2 ≤ ((3 - 1 + (3 * 3 - 4) : ℕ) : ℕ∞) := by
        refine hle.trans ?_
        calc complexity (threshold 3 1) + complexity (threshold 3 2)
            ≤ ((3 - 1 : ℕ) : ℕ∞) + ((3 * 3 - 4 : ℕ) : ℕ∞) := add_le_add h1 h2
          _ = ((3 - 1 + (3 * 3 - 4) : ℕ) : ℕ∞) := by push_cast; ring
      refine this.trans ?_
      apply Nat.cast_le.mpr
      have hs3 : (3:ℕ).sqrt = 1 := by
        have : (1:ℕ) = (3:ℕ).sqrt := Nat.eq_sqrt.mpr (by constructor <;> norm_num)
        omega
      rw [hs3]; norm_num
  · exact opComplexity_two_le_sqrt n h

end ThreshMon

/-! ### Sergeev's Theorem 1, assertion (i) -/

namespace ThreshMon

open Cslib.Circuits

/-- A `ℕ∞`-combination helper: bound a sum of a cast and three `ℕ∞` pieces by the cast of the
ℕ sum. -/
theorem enat_add_four {a A1 A2 A3 : ℕ} {C1 C2 C3 : ℕ∞}
    (h1 : C1 ≤ (A1:ℕ∞)) (h2 : C2 ≤ (A2:ℕ∞)) (h3 : C3 ≤ (A3:ℕ∞)) :
    (a:ℕ∞) + C1 + C2 + C3 ≤ ((a + A1 + A2 + A3 : ℕ) : ℕ∞) := by
  rw [show ((a + A1 + A2 + A3 : ℕ) : ℕ∞) = (a:ℕ∞) + (A1:ℕ∞) + (A2:ℕ∞) + (A3:ℕ∞) by push_cast; ring]
  exact add_le_add (add_le_add (add_le_add (le_refl _) h1) h2) h3

/-- **Theorem 1 (i), constant `k`.**  Suppose `b` bounds `S_k^m` for all `k ≤ m ≤ 2k` (the paper's
`b_k`, an opaque constant in `k`).  Then for every `k` in the regime `2 ≤ k < 3·2^(log₂k−1)` and
every `n ≥ k`, `C(S_k^n) ≤ 2·⌊log₂ k⌋·n + A_k·√n` with `A_k = Abound b k`. -/
theorem theorem1_regime_i
    (b : ℕ → ℕ)
    (hbase : ∀ k n : ℕ, k ≤ n → n ≤ 2 * k → opComplexity n k ≤ ((b k : ℕ) : ℕ∞)) :
    ∀ k : ℕ, RegimeI k → ∀ n : ℕ, k ≤ n →
      opComplexity n k ≤ ((2 * Nat.log2 k * n + Abound b k * n.sqrt : ℕ) : ℕ∞) := by
  intro k0 hreg0
  induction k0 using Nat.strong_induction_on with
  | _ k hkIH =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n hnIH =>
  intro hkn
  rcases eq_or_lt_of_le hreg0.1 with hk2 | hk3
  · -- k = 2: use the unconditional bound `potBound_two`
    subst hk2
    have hlog2 : Nat.log2 2 = 1 := by decide
    have hAb : Abound b 2 = 7 := Abound_of_le_two b (by omega)
    rw [hlog2, hAb]
    have : (2 * 1 * n + 7 * n.sqrt : ℕ) = 2 * n + 7 * n.sqrt := by ring
    rw [this]
    exact potBound_two n hkn
  · -- k ≥ 3, and `RegimeI` excludes `k = 3`, so `4 ≤ k`
    have hk4 : 4 ≤ k := by
      rcases Nat.lt_or_ge k 4 with h | h
      · -- k = 3 not in RegimeI
        exfalso
        obtain ⟨_, hlt⟩ := hreg0
        have hk3 : k = 3 := by omega
        subst hk3
        have hlog3 : Nat.log2 3 = 1 := by decide
        rw [hlog3] at hlt
        norm_num at hlt
      · exact h
    rcases Nat.lt_or_ge n (2 * k + 1) with hsmall | hbig
    · -- base regime `n ≤ 2k`
      refine (hbase k n hkn (by omega)).trans ?_
      apply Nat.cast_le.mpr
      have hbA : b k ≤ Abound b k := Abound_ge_b b (by omega)
      have hs1 : 1 ≤ n.sqrt := Nat.sqrt_pos.mpr (by omega)
      calc b k ≤ Abound b k := hbA
        _ = Abound b k * 1 := (Nat.mul_one _).symm
        _ ≤ 2 * Nat.log2 k * n + Abound b k * n.sqrt := by
            nlinarith [hs1, Nat.zero_le (Nat.log2 k), Nat.zero_le n]
    · -- step regime `n > 3k`
      have h3k : 2 * k < n := by omega
      -- children index facts
      have hceil_ge : k ≤ (n + 1) / 2 := by rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]; omega
      have hfloor_ge : k / 2 ≤ n / 2 := by omega
      have hn9 : 9 ≤ n := by omega
      have hceil_lt : (n + 1) / 2 < n := by omega
      have hfloor_lt : n / 2 < n := by omega
      -- merge term bound
      have hmerge : ecomplexity interp (opThreshold (k + k/2) k) ≤ ((b k : ℕ) : ℕ∞) := by
        have hmle : k + k/2 ≤ 2 * k := by omega
        exact hbase k (k + k/2) (by omega) hmle
      -- the two induction hypotheses
      have hIH1 : opComplexity ((n+1)/2) k ≤
          ((2 * Nat.log2 k * ((n+1)/2) + Abound b k * ((n+1)/2).sqrt : ℕ) : ℕ∞) :=
        hnIH ((n+1)/2) hceil_lt hceil_ge
      have hkhalf : RegimeI (k/2) := RegimeI.half k hreg0 (by omega)
      have hIH2 : opComplexity (n/2) (k/2) ≤
          ((2 * Nat.log2 (k/2) * (n/2) + Abound b (k/2) * (n/2).sqrt : ℕ) : ℕ∞) :=
        hkIH (k/2) (by omega) hkhalf (n/2) hfloor_ge
      -- assemble via recursion + step_arith
      refine (opComplexity_rec n k).trans ?_
      refine (enat_add_four (a := 2*(n/2))
        (A1 := 2 * Nat.log2 k * ((n+1)/2) + Abound b k * ((n+1)/2).sqrt)
        (A2 := 2 * Nat.log2 (k/2) * (n/2) + Abound b (k/2) * (n/2).sqrt)
        (A3 := b k) hIH1 hIH2 hmerge).trans ?_
      apply Nat.cast_le.mpr
      -- step_arith with A = Abound b k, A' = Abound b (k/2), Bk = b k
      have hAdef : Abound b k = 4 * Abound b (k/2) + b k + 1 := Abound_of_gt_two b (by omega)
      have hgap := sqrt_gap_four_mul n hn9
      have hd1 := sqrt_gap_ge_one n hn9
      exact step_arith n k (Abound b k) (Abound b (k/2)) (b k) (by omega) hAdef hgap hd1


end ThreshMon


/-!
# Sergeev's Theorem 1, assertion (ii): the `(2 p_k + 1) n + O(log^{p_k} n)` bound

Below we prove the *constant-`k`* part of Theorem 1 of Sergeev's paper, assertion (ii):

  `C(S_k^n) ≤ (2·⌊log₂ k⌋ + 1)·n + a_k·⌈log₂ n⌉^{⌊log₂ k⌋}`
  for `3·2^{p-1} ≤ k < 2^{p+1}`, i.e. `p = ⌊log₂ k⌋` with `3·2^{p-1} ≤ k`.

Since `p = ⌊log₂ k⌋` always satisfies `2^p ≤ k < 2^{p+1}`, the two regimes of Theorem 1 are
exactly the two halves of `[2^p, 2^{p+1})` split at `3·2^{p-1}`; assertion (ii) covers the upper
half `k ≥ 3·2^{p-1}`.  The residual term is `O(log^{p} n)`: with `p = ⌊log₂ k⌋`, the bound reads
`(2p+1)n + a_k·⌈log₂ n⌉^p`.

## Strategy

The proof is structurally identical to part (i) — a two-level induction (strong induction on `k`,
which stays inside regime (ii) because it is closed under `k ↦ k/2`, nested with strong induction
on `n`) — but the potential is now a polynomial in `⌈log₂ n⌉` rather than `√n`:

* `PotBoundII k A n : C(S_k^n) ≤ (2·log₂ k + 1)·n + A·⌈log₂ n⌉^{log₂ k}`.
* The constant `Aseq b k = Aseq b (k/2) + b k` (base `0` at `k ≤ 1`) mirrors the paper's
  `a_k = a_{⌊k/2⌋} + b_k` from (7).
* The recursion `opComplexity_rec` splits `n ↦ ⌈n/2⌉, ⌊n/2⌋`.  Writing `p = ⌊log₂ k⌋` and
  `c = ⌈log₂ n⌉` (so `⌈log₂ ⌈n/2⌉⌉ = c - 1 = ⌈log₂ n⌉ - 1` and `⌈log₂ ⌊n/2⌋⌉ ≤ c - 1`), the
  residual terms are dominated by the binomial identity `resid_le`:

    `(B + C)·x^p + B·x^{p-1} + C ≤ (B + C)·(x+1)^p`   (`x = c - 1`),

  which is exactly the paper's `a_k x^p + a_{⌊k/2⌋} x^{p-1} + b_k ≤ a_k (x + 1)^p`.

## Main results

* `ThreshMon.RegimeII`: the regime `3 ≤ k ∧ 3·2^(log₂ k − 1) ≤ k`.
* `ThreshMon.Aseq`: the `⌈log₂ n⌉`-coefficient constant `a_k`.
* `ThreshMon.PotBoundII`: the potential `C(S_k^n) ≤ (2 log₂ k + 1)n + A·⌈log₂ n⌉^{log₂ k}`.
* `ThreshMon.resid_le`: the binomial residual inequality.
* `ThreshMon.step_arith_ii`: the induction-step arithmetic.
* `ThreshMon.theorem1_regime_ii`: assertion (ii) with the explicit potential (for an arbitrary
  base-regime constant `b`).
* `ThreshMon.theorem1_ii_unconditional`: assertion (ii) with `b = baseConst`, no hypotheses.
* `ThreshMon.theorem1_ii_unconditional_paper_form`: assertion (ii) as
  `∃ A_k, C(S_k^n) ≤ (2 p_k + 1)·n + A_k·⌈log₂ n⌉^{p_k}`.
-/

namespace ThreshMon

open Cslib.Circuits

/-! ### The coefficient sequence `a_k` -/

/-- The `⌈log₂ n⌉`-coefficient constant, the paper's `a_k = a_{⌊k/2⌋} + b_k` (equation (7)).
It is `0` for `k ≤ 1` and satisfies `Aseq b k = Aseq b (k/2) + b k` for `k ≥ 2`. -/
def Aseq (b : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k ≤ 1 then 0 else Aseq b (k/2) + b k
termination_by k
decreasing_by omega

theorem Aseq_base (b : ℕ → ℕ) (k : ℕ) (h : k ≤ 1) : Aseq b k = 0 := by
  rw [Aseq, if_pos h]

theorem Aseq_succ (b : ℕ → ℕ) {k : ℕ} (h : 2 ≤ k) : Aseq b k = Aseq b (k/2) + b k := by
  rw [Aseq, if_neg (by omega)]

theorem Aseq_ge_b (b : ℕ → ℕ) {k : ℕ} (h : 2 ≤ k) : b k ≤ Aseq b k := by
  rw [Aseq_succ b h]; omega

/-! ### The regime `3·2^{p-1} ≤ k` -/

/-- The exponent regime of assertion (ii): `3 ≤ k` and `3·2^(log₂ k − 1) ≤ k`.  (The upper bound
`k < 2^(log₂ k + 1)` of the paper is automatic for `p = ⌊log₂ k⌋`.) -/
def RegimeII (k : ℕ) : Prop := 3 ≤ k ∧ 3 * 2 ^ (Nat.log2 k - 1) ≤ k

/-- Regime (ii) is closed under `k ↦ k/2` for `k ≥ 6`. -/
theorem RegimeII.half (k : ℕ) (hk6 : 6 ≤ k) (h : RegimeII k) : RegimeII (k/2) := by
  obtain ⟨hk3, hle⟩ := h
  have hlog : Nat.log2 (k/2) + 1 = Nat.log2 k := log2_half_succ k (by omega)
  constructor
  · omega
  · have e : Nat.log2 (k/2) = Nat.log2 k - 1 := by omega
    rw [e]
    have hL2 : 2 ≤ Nat.log2 k := by
      rw [Nat.log2_eq_log_two, Nat.le_log_iff_pow_le (by norm_num:1<2) (by omega)]
      simpa using (show 4 ≤ k by omega)
    have hexp : Nat.log2 k - 1 - 1 = Nat.log2 k - 2 := by omega
    rw [hexp]
    set t := 2 ^ (Nat.log2 k - 2) with ht
    have hp : 2 ^ (Nat.log2 k - 1) = 2 * t := by
      rw [ht, show Nat.log2 k - 1 = (Nat.log2 k - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hp] at hle
    omega

/-- Every `k` in regime (ii) either is `3` (whose half is the base case `S_1`) or is `≥ 6`
(where `RegimeII.half` applies). -/
theorem RegimeII.k_eq_three_or_ge_six (k : ℕ) (h : RegimeII k) : k = 3 ∨ 6 ≤ k := by
  obtain ⟨hk3, hle⟩ := h
  rcases Nat.lt_or_ge k 6 with hlt | hge
  · left
    interval_cases k
    · rfl
    · have : Nat.log2 4 = 2 := by decide
      rw [this] at hle; norm_num at hle
    · have : Nat.log2 5 = 2 := by decide
      rw [this] at hle; norm_num at hle
  · right; exact hge

/-! ### The potential and the `k = 1` base case -/

/-- The potential propagated by the induction:
`C(S_k^n) ≤ (2·log₂ k + 1)·n + A·⌈log₂ n⌉^{log₂ k}`. -/
def PotBoundII (k A n : ℕ) : Prop :=
  opComplexity n k ≤ (((2 * Nat.log2 k + 1) * n + A * (Nat.clog 2 n) ^ (Nat.log2 k) : ℕ) : ℕ∞)

/-- The base case `k = 1`: `C(S_1^n) = C(T_n^1) ≤ n - 1 ≤ n = (2·0+1)·n + 0·⌈log₂n⌉^0`. -/
theorem potBound_one_II (n : ℕ) (hn : 1 ≤ n) : PotBoundII 1 0 n := by
  unfold PotBoundII
  have h1 := opComplexity_one_le n hn
  have hlog : Nat.log2 1 = 0 := by decide
  rw [hlog]
  have hR : ((2 * 0 + 1) * n + 0 * (Nat.clog 2 n) ^ 0 : ℕ) = n := by simp
  rw [hR]
  exact h1.trans (Nat.cast_le.mpr (Nat.sub_le n 1))

/-! ### The binomial residual inequality and step arithmetic -/

/-- The binomial residual inequality `(B + C)·x^p + B·x^{p-1} + C ≤ (B + C)·(x+1)^p`, which is
the paper's `a_k x^p + a_{⌊k/2⌋} x^{p-1} + b_k ≤ a_k (x + 1)^p` with `B = a_{⌊k/2⌋}`, `C = b_k`,
`x = ⌈log₂ n⌉ - 1`.  It rests on `x^p + x^{p-1} ≤ (x + 1)^p`. -/
theorem resid_le (x p B C : ℕ) (hx : 1 ≤ x) (hp : 1 ≤ p) :
    (B + C) * x^p + B * x^(p-1) + C ≤ (B + C) * (x+1)^p := by
  have hxp : x^p = x * x^(p-1) := by
    rw [show x^p = x^((p-1)+1) from by rw [Nat.sub_add_cancel hp], pow_succ']
  have hx1p : (x+1)^p = (x+1) * (x+1)^(p-1) := by
    rw [show (x+1)^p = (x+1)^((p-1)+1) from by rw [Nat.sub_add_cancel hp], pow_succ']
  have hpow : x^p + x^(p-1) ≤ (x+1)^p := by
    have h1 : x^(p-1) ≤ (x+1)^(p-1) := Nat.pow_le_pow_left (by omega) _
    rw [hxp, hx1p]
    nlinarith [Nat.mul_le_mul_left (x+1) h1]
  have hC : C ≤ C * x^(p-1) := by
    have hpos : 0 < x^(p-1) := by
      rcases Nat.eq_zero_or_pos (p-1) with h | h
      · rw [h]; simp
      · exact pow_pos (by omega) _
    have := Nat.le_mul_of_pos_right C hpos
    simpa using this
  nlinarith [hpow, hC, Nat.zero_le B, Nat.zero_le C]

/-- The induction-step arithmetic.  With `A = A' + Bk`, `cu = c - 1` (so `c = ⌈log₂ n⌉` and
`cu = ⌈log₂ ⌈n/2⌉⌉`), `fl ≤ c - 1` (so `fl = ⌈log₂ ⌊n/2⌋⌉ ≤ ⌈log₂ ⌈n/2⌉⌉`), substituting the
recursion and the two potentials into the right-hand side of equation (5) yields the potential at
level `c`. -/
theorem step_arith_ii (n k A A' Bk c cu fl : ℕ) (hk : 3 ≤ k)
    (hA : A = A' + Bk)
    (hcu : cu = c - 1) (hfl : fl ≤ c - 1) (hc : 2 ≤ c) :
    2*(n/2) + ((2*Nat.log2 k + 1)*((n+1)/2) + A * cu^(Nat.log2 k))
      + ((2*Nat.log2 (k/2) + 1)*(n/2) + A' * fl^(Nat.log2 (k/2))) + Bk
    ≤ (2*Nat.log2 k + 1)*n + A * c^(Nat.log2 k) := by
  set p := Nat.log2 k with hp
  have hp1 : 1 ≤ p := by
    have hpos : 0 < Nat.log2 k := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_pos_iff.mpr ⟨by omega, by norm_num⟩
    omega
  have hlog : Nat.log2 (k/2) = p - 1 := by
    have := ThreshMon.log2_half_succ k (by omega); omega
  have hcu1 : 1 ≤ cu := by omega
  have hcu_eq : cu + 1 = c := by omega
  have hflcu : fl ≤ cu := by omega
  have hres := resid_le cu p A' Bk hcu1 hp1
  rw [← hA, hcu_eq] at hres
  have hflp : fl^(p-1) ≤ cu^(p-1) := Nat.pow_le_pow_left hflcu _
  have hAfl : A' * fl^(p-1) ≤ A' * cu^(p-1) := Nat.mul_le_mul_left _ hflp
  have hres' : A * cu^p + A' * fl^(p-1) + Bk ≤ A * c^p := by
    have : A * cu^p + A' * fl^(p-1) + Bk ≤ A * cu^p + A' * cu^(p-1) + Bk := by omega
    exact this.trans hres
  have hlin1 : 2*(n/2) + (2*(p-1)+1)*(n/2) = (2*p+1)*(n/2) := by
    rw [← Nat.add_mul]; congr 1; omega
  have hlin2 : (2*p+1)*(n/2) + (2*p+1)*((n+1)/2) = (2*p+1)*n := by
    rw [← Nat.mul_add]; congr 1; omega
  rw [hlog]
  nlinarith [hres', hlin1, hlin2, Nat.zero_le A, Nat.zero_le p, Nat.zero_le (n/2),
    Nat.zero_le ((n+1)/2), Nat.zero_le n]

/-! ### The inner induction on `n` -/

/-- Inner induction on `n` for fixed `k` in regime (ii), assuming the half-case bounds `khalf`
for all `m ≥ k/2`.  Base regime `n ≤ 3k` uses `hbase`; the step `n > 2k` uses the recursion,
both induction hypotheses, and `step_arith_ii`. -/
theorem regimeII_inner (b : ℕ → ℕ)
    (hbase : ∀ k n : ℕ, k ≤ n → n ≤ 2 * k → opComplexity n k ≤ ((b k : ℕ) : ℕ∞))
    {k : ℕ} (hreg : RegimeII k)
    (khalf : ∀ m, k/2 ≤ m → PotBoundII (k/2) (Aseq b (k/2)) m) :
    ∀ n, k ≤ n → PotBoundII k (Aseq b k) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n hnIH =>
  intro hkn
  unfold PotBoundII
  have hk2 : 2 ≤ k := by have := hreg.1; omega
  rcases Nat.lt_or_ge n (2 * k + 1) with hsmall | hbig
  · -- base regime `n ≤ 2k`
    refine (hbase k n hkn (by omega)).trans ?_
    apply Nat.cast_le.mpr
    have hbA : b k ≤ Aseq b k := Aseq_ge_b b (by omega)
    have hxpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    have hxp1 : 1 ≤ (Nat.clog 2 n) ^ (Nat.log2 k) := Nat.one_le_pow (Nat.log2 k) (Nat.clog 2 n) (by omega)
    calc b k ≤ Aseq b k := hbA
      _ = Aseq b k * 1 := (Nat.mul_one _).symm
      _ ≤ Aseq b k * (Nat.clog 2 n) ^ (Nat.log2 k) := Nat.mul_le_mul_left _ hxp1
      _ ≤ (2 * Nat.log2 k + 1) * n + Aseq b k * (Nat.clog 2 n) ^ (Nat.log2 k) := Nat.le_add_left _ _
  · -- step regime `n > 3k`
    have h3k : 2 * k < n := by omega
    have hk3 : 3 ≤ k := hreg.1
    have hceil_ge : k ≤ (n + 1) / 2 := by rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]; omega
    have hceil_lt : (n + 1) / 2 < n := by omega
    have hfloor_khalf : k/2 ≤ n / 2 := by omega
    have hn2 : 2 ≤ n := by omega
    -- merge term bound from `hbase`
    have hmerge : ecomplexity interp (opThreshold (k + k/2) k) ≤ ((b k : ℕ) : ℕ∞) := by
      have hmle : k + k/2 ≤ 2 * k := by omega
      exact hbase k (k + k/2) (by omega) hmle
    -- inner IH at `⌈n/2⌉`
    have hIH1 : opComplexity ((n+1)/2) k ≤
        (((2 * Nat.log2 k + 1) * ((n+1)/2) + Aseq b k * (Nat.clog 2 ((n+1)/2)) ^ (Nat.log2 k) : ℕ) : ℕ∞) :=
      hnIH ((n+1)/2) hceil_lt hceil_ge
    -- half IH at `⌊n/2⌋`
    have hIH2 : opComplexity (n/2) (k/2) ≤
        (((2 * Nat.log2 (k/2) + 1) * (n/2) + Aseq b (k/2) * (Nat.clog 2 (n/2)) ^ (Nat.log2 (k/2)) : ℕ) : ℕ∞) :=
      khalf (n/2) hfloor_khalf
    refine (opComplexity_rec n k).trans ?_
    refine (enat_add_four (a := 2*(n/2))
      (A1 := (2 * Nat.log2 k + 1) * ((n+1)/2) + Aseq b k * (Nat.clog 2 ((n+1)/2)) ^ (Nat.log2 k))
      (A2 := (2 * Nat.log2 (k/2) + 1) * (n/2) + Aseq b (k/2) * (Nat.clog 2 (n/2)) ^ (Nat.log2 (k/2)))
      (A3 := b k) hIH1 hIH2 hmerge).trans ?_
    apply Nat.cast_le.mpr
    have hAdef : Aseq b k = Aseq b (k/2) + b k := Aseq_succ b (by omega)
    have hclogrec : Nat.clog 2 n = Nat.clog 2 ((n+1)/2) + 1 := by
      rw [Nat.clog_of_two_le (by norm_num) hn2]; norm_num
    have hcu : Nat.clog 2 ((n+1)/2) = Nat.clog 2 n - 1 := by omega
    have hfl : Nat.clog 2 (n/2) ≤ Nat.clog 2 n - 1 := by
      have hm : Nat.clog 2 (n/2) ≤ Nat.clog 2 ((n+1)/2) := Nat.clog_mono_right 2 (by omega)
      omega
    have hc : 2 ≤ Nat.clog 2 n := by
      rw [Nat.clog_of_two_le (by norm_num) hn2] at hclogrec
      have : 1 ≤ Nat.clog 2 ((n+1)/2) := Nat.clog_pos (by norm_num) (by omega)
      omega
    exact step_arith_ii n k (Aseq b k) (Aseq b (k/2)) (b k) (Nat.clog 2 n) (Nat.clog 2 ((n+1)/2))
      (Nat.clog 2 (n/2)) hk3 hAdef hcu hfl hc

/-! ### Sergeev's Theorem 1, assertion (ii) -/

/-- **Theorem 1 (ii), constant `k`.**  Suppose `b` bounds `S_k^m` for all `k ≤ m ≤ 2k` (the paper's
`b_k`, an opaque constant in `k`).  Then for every `k` in the regime `3 ≤ k` with
`3·2^(log₂ k − 1) ≤ k` and every `n ≥ k`,

  `C(S_k^n) ≤ (2·⌊log₂ k⌋ + 1)·n + a_k·⌈log₂ n⌉^{⌊log₂ k⌋}`   with `a_k = Aseq b k`.

The proof is a strong induction on `k` (regime (ii) is closed under `k ↦ k/2`) nesting the inner
induction `regimeII_inner` on `n`. -/
theorem theorem1_regime_ii
    (b : ℕ → ℕ)
    (hbase : ∀ k n : ℕ, k ≤ n → n ≤ 2 * k → opComplexity n k ≤ ((b k : ℕ) : ℕ∞)) :
    ∀ k : ℕ, RegimeII k → ∀ n : ℕ, k ≤ n → PotBoundII k (Aseq b k) n := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k hkIH =>
  intro hreg
  have khalf : ∀ m, k/2 ≤ m → PotBoundII (k/2) (Aseq b (k/2)) m := by
    intro m hm
    rcases RegimeII.k_eq_three_or_ge_six k hreg with hk3 | hk6
    · -- k = 3: k/2 = 1, the base case
      subst hk3
      have hd : (3:ℕ)/2 = 1 := by norm_num
      have hA1 : Aseq b ((3:ℕ)/2) = 0 := by rw [hd]; exact Aseq_base b 1 (le_refl 1)
      rw [hd, hA1]
      exact potBound_one_II m (by omega)
    · -- k ≥ 6: recurse on `k/2`
      have hr2 : RegimeII (k/2) := RegimeII.half k hk6 hreg
      have hlt : k/2 < k := by
        have hkpos : 0 < k := by omega
        exact Nat.div_lt_self hkpos (by norm_num)
      exact hkIH (k/2) hlt hr2 m hm
  exact regimeII_inner b hbase hreg khalf



/-! ### The two regimes of Theorem 1 cover every constant `k ≥ 2`

Assertions (i) and (ii) split `k` at the threshold `3·2^{p-1}` with `p = ⌊log₂ k⌋`: part (i) is the
lower half `2^p ≤ k < 3·2^{p-1}` and part (ii) the upper half `3·2^{p-1} ≤ k < 2^{p+1}`.  Since
`2^p ≤ k` always holds (indeed `p = ⌊log₂ k⌋` is defined so that `2^p ≤ k < 2^{p+1}`), the two
regimes together describe every `k ≥ 2`. -/

/-- Regimes (i) and (ii) cover every `k ≥ 2`. -/
theorem regime_partition (k : ℕ) (hk : 2 ≤ k) : RegimeI k ∨ RegimeII k := by
  have hp1 : 1 ≤ Nat.log2 k := by
    rw [Nat.log2_eq_log_two, Nat.le_log_iff_pow_le (by norm_num:1<2) (by omega)]
    simpa using hk
  rcases Nat.lt_or_ge k (3 * 2 ^ (Nat.log2 k - 1)) with h | h
  · left; exact ⟨hk, h⟩
  · right
    refine ⟨?_, h⟩
    have h3 : 3 ≤ 3 * 2 ^ (Nat.log2 k - 1) := by
      have : 1 ≤ 2 ^ (Nat.log2 k - 1) := Nat.one_le_pow _ 2 (by omega)
      omega
    omega


/-! ### The base-regime constant `b_k`, and Theorem 1 without hypotheses

The paper's induction uses `C(S_k^n) ≤ b_k = O(k log k)` for `k ≤ n ≤ 2k` as its basis, with
`b_k` an opaque constant in `k`.  We supply the explicit constant
`baseConst k = 2·k·k·4^k` (`ThreshMon.hbase_concrete`), so Theorem 1 no longer needs `b` or `hbase`
as hypotheses: the only restrictions left are the paper's regime conditions on the constant `k`. -/

/-- The explicit base-regime constant `b_k = 2·k·k·4^k`. -/
def baseConst (k : ℕ) : ℕ := 2 * k * k * 4 ^ k

/-- The base-regime hypothesis `hbase` holds for `b = baseConst`. -/
theorem hbase_baseConst :
    ∀ k n : ℕ, k ≤ n → n ≤ 2 * k → opComplexity n k ≤ ((baseConst k : ℕ) : ℕ∞) := by
  intro k n hkn hnk
  exact hbase_concrete n k hkn hnk

/-- **Theorem 1 (i), unconditional.**  For `k` in regime (i) and every `n ≥ k`,
`C(S_n^k) ≤ 2·⌊log₂k⌋·n + A·√n` for the explicit constant `A = Abound baseConst k`. -/
theorem theorem1_i_unconditional (k : ℕ) (hreg : RegimeI k) (n : ℕ) (hkn : k ≤ n) :
    opComplexity n k ≤ ((2 * Nat.log2 k * n + Abound baseConst k * n.sqrt : ℕ) : ℕ∞) :=
  theorem1_regime_i baseConst hbase_baseConst k hreg n hkn

/-- **Theorem 1 (i), unconditional, paper form.**  There is a constant `A_k` (depending only on
`k`) with `C(S_n^k) ≤ 2·⌊log₂k⌋·n + A_k·√n` for all `n ≥ k`. -/
theorem theorem1_i_unconditional_paper_form (k : ℕ) (hreg : RegimeI k) :
    ∃ A : ℕ, ∀ n : ℕ, k ≤ n →
      opComplexity n k ≤ ((2 * Nat.log2 k * n + A * n.sqrt : ℕ) : ℕ∞) :=
  ⟨Abound baseConst k, theorem1_i_unconditional k hreg⟩

/-- **Theorem 1 (ii), unconditional.**  For `k` in regime (ii) and every `n ≥ k`,
`C(S_n^k) ≤ (2·⌊log₂k⌋+1)·n + a_k·⌈log₂n⌉^{⌊log₂k⌋}` with `a_k = Aseq baseConst k`. -/
theorem theorem1_ii_unconditional (k : ℕ) (hreg : RegimeII k) (n : ℕ) (hkn : k ≤ n) :
    PotBoundII k (Aseq baseConst k) n :=
  theorem1_regime_ii baseConst hbase_baseConst k hreg n hkn

/-- **Theorem 1 (ii), unconditional, paper form.** -/
theorem theorem1_ii_unconditional_paper_form (k : ℕ) (hreg : RegimeII k) :
    ∃ A : ℕ, ∀ n : ℕ, k ≤ n →
      opComplexity n k ≤ (((2 * Nat.log2 k + 1) * n + A * (Nat.clog 2 n) ^ (Nat.log2 k) : ℕ) : ℕ∞) :=
  ⟨Aseq baseConst k, theorem1_ii_unconditional k hreg⟩

/-- **Theorem 1, both assertions, unconditional.**  For every constant `k ≥ 2` and every `n ≥ k`,
one of the two regime bounds holds, with the explicit constants derived from `baseConst`. -/
theorem theorem1_unconditional (k : ℕ) (hk : 2 ≤ k) :
    (∃ A : ℕ, ∀ n : ℕ, k ≤ n →
        opComplexity n k ≤ ((2 * Nat.log2 k * n + A * n.sqrt : ℕ) : ℕ∞)) ∨
    (∃ A : ℕ, ∀ n : ℕ, k ≤ n →
        opComplexity n k ≤ (((2 * Nat.log2 k + 1) * n + A * (Nat.clog 2 n) ^ (Nat.log2 k) : ℕ) : ℕ∞)) := by
  rcases regime_partition k hk with h | h
  · exact Or.inl (theorem1_i_unconditional_paper_form k h)
  · exact Or.inr (theorem1_ii_unconditional_paper_form k h)


end ThreshMon
