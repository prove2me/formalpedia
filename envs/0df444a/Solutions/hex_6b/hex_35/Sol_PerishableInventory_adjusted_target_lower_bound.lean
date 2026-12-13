-- Prove2me | solution 1 for PerishableInventory.adjusted_target_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:52:03.964968+00:00
-- url     : https://prove2.me/submissions/aff1f5fc-3949-491c-bb7a-b55b146b528b

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! Proof of `adjusted_target_lower_bound` (Theorem 2, Step 1, of "A 1.543 Guarantee for
Base-Stock Policies in Perishable Inventory Systems"). Fix an environment and a policy, write
`Y_i` for the stock after ordering, `Ȳ_i = min Y_i z*` and `Z_i = D_i + ⋯ + D_{i+m-1}`. Window `i`
is selected when its `m` dates are low (demand below `z*`) and the run of low dates right after
it has a length in `mℕ`. Selected windows are disjoint, so pathwise the expiry in the first
`n + m - 1` periods covers `∑_{i<n} 1{sel_i} (Ȳ_i - Z_i)⁺`. The run after window `i` is
independent of `𝓕_{i+m}`, so a selection has probability at least `λ`; freezing the independent
demands gives `E g(Y_i) ≥ E g(Ȳ_i)` and `E (Ȳ_i - Z_i)⁺ = E ψ(Ȳ_i)`. Finally
`g + λ w ψ ≥ g(s_adj) + λ w ψ(s_adj)` on `[0, ∞)`. -/

/-! ## Pathwise FIFO facts for the dynamics from an empty store -/

/-- Every bucket of the pre-order stock is nonnegative. -/
lemma atl_preInv_nonneg (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, 0 ≤ preInv m d y t k := by
  intro t
  induction t with
  | zero => intro k; simp [preInv]
  | succ t ih =>
    intro k
    simp only [preInv, ageStock]
    split_ifs
    · unfold leftover
      refine le_min ?_ (le_max_left _ _)
      unfold postOrder
      split_ifs
      · exact add_nonneg (ih _) (le_max_left _ _)
      · exact ih _
    · exact le_rfl

lemma atl_postInv_nonneg (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) : 0 ≤ postInv m d y t k := by
  unfold postInv postOrder
  split_ifs
  · exact add_nonneg (atl_preInv_nonneg m d y t k) (le_max_left _ _)
  · exact atl_preInv_nonneg m d y t k

lemma atl_expiry_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ expiry m d y t := by
  unfold expiry leftover
  exact le_min (atl_postInv_nonneg m d y t 0) (le_max_left _ _)

lemma atl_stock_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ stockAfterOrder m d y t :=
  Finset.sum_nonneg (fun k _ => atl_postInv_nonneg m d y t k)

/-- FIFO partial sums: the leftovers of the `K + 1` oldest buckets total
`(v 0 + ⋯ + v K - d)⁺`. -/
lemma atl_fifo_sum (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (d : ℝ) (hd : 0 ≤ d) (K : ℕ) :
    ∑ i ∈ Finset.range (K + 1), leftover v d i
      = max 0 ((∑ i ∈ Finset.range (K + 1), v i) - d) := by
  induction K with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, leftover]
    exact min_eq_right (max_le (hv 0) (by linarith))
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    unfold leftover
    rw [Finset.sum_range_succ (fun j => v j) (K + 1)]
    have hvK := hv (K + 1)
    rcases le_total d (∑ i ∈ Finset.range (K + 1), v i) with h | h
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), min_eq_right (max_le hvK (by linarith)), zero_add]

lemma atl_postOrder_ne (m : ℕ) (x : ℕ → ℝ) (r : ℝ) (k : ℕ) (hk : k ≠ m - 1) :
    postOrder m x r k = x k := by
  simp [postOrder, hk]

/-- One period of the old-stock recursion. -/
lemma atl_step (m : ℕ) (d y : ℕ → ℝ) (s n : ℕ) (hn : n + 1 ≤ m) (hd : 0 ≤ d s) :
    (∑ k ∈ Finset.range n, postInv m d y (s + 1) k) + expiry m d y s
      = max 0 ((∑ k ∈ Finset.range (n + 1), postInv m d y s k) - d s) := by
  rw [← atl_fifo_sum (postInv m d y s) (atl_postInv_nonneg m d y s) (d s) hd n,
    Finset.sum_range_succ']
  unfold expiry
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  show postOrder m (preInv m d y (s + 1)) (y (s + 1)) k
    = leftover (postOrder m (preInv m d y s) (y s)) (d s) (k + 1)
  rw [atl_postOrder_ne m _ _ k (by omega)]
  simp only [preInv, ageStock, if_pos (show k + 1 < m by omega)]

/-- Old stock: the post-order stock of period `t + j` with at most `m - j` periods of life. -/
noncomputable def atl_old (m : ℕ) (d y : ℕ → ℝ) (t j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m - j), postInv m d y (t + j) k

lemma atl_old_step (m : ℕ) (d y : ℕ → ℝ) (t j : ℕ) (hj : j < m) (hd : 0 ≤ d (t + j)) :
    atl_old m d y t (j + 1) + expiry m d y (t + j) = max 0 (atl_old m d y t j - d (t + j)) := by
  unfold atl_old
  have e1 : t + (j + 1) = t + j + 1 := by ring
  have e2 : m - j = (m - (j + 1)) + 1 := by omega
  rw [e1, e2]
  exact atl_step m d y (t + j) (m - (j + 1)) (by omega) hd

/-- Window lemma: `Y_t - (d_t + ⋯ + d_{t+m-1}) ≤ E_t + ⋯ + E_{t+m-1}`. -/
lemma atl_window (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) (hd : ∀ j < m, 0 ≤ d (t + j)) :
    stockAfterOrder m d y t - ∑ j ∈ Finset.range m, d (t + j)
      ≤ ∑ j ∈ Finset.range m, expiry m d y (t + j) := by
  have key : ∀ J, J ≤ m → atl_old m d y t 0 - ∑ j ∈ Finset.range J, d (t + j)
      ≤ ∑ j ∈ Finset.range J, expiry m d y (t + j) + atl_old m d y t J := by
    intro J
    induction J with
    | zero => intro _; simp
    | succ J ih =>
      intro hJ
      have h1 := ih (by omega)
      have h2 := atl_old_step m d y t J (by omega) (hd J (by omega))
      have h3 := le_max_right 0 (atl_old m d y t J - d (t + J))
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have h0 : atl_old m d y t 0 = stockAfterOrder m d y t := by
    unfold atl_old stockAfterOrder
    simp
  have hm0 : atl_old m d y t m = 0 := by
    unfold atl_old
    simp
  have hk := key m le_rfl
  rw [h0, hm0] at hk
  linarith

/-! ## Selected windows -/

/-- Window `i` is selected: its `m` dates are low (demand below `z`) and the run of low dates
right after it has a length that is a multiple of `m`. -/
def atl_sel (m : ℕ) (d : ℕ → ℝ) (z : ℝ) (i : ℕ) : Prop :=
  (∀ j < m, d (i + j) < z) ∧
    ∃ q : ℕ, (∀ j < q * m, d (i + m + j) < z) ∧ ¬ d (i + m + q * m) < z

/-- Selected windows are disjoint. -/
lemma atl_sel_disjoint (m : ℕ) (d : ℕ → ℝ) (z : ℝ) (i i' : ℕ) (hii : i < i')
    (hi : atl_sel m d z i) (hi' : atl_sel m d z i') : i + m ≤ i' := by
  by_contra hcon
  obtain ⟨-, q, hq1, hq2⟩ := hi
  obtain ⟨hl', q', hq1', hq2'⟩ := hi'
  have hab : i + m + q * m = i' + m + q' * m := by
    rcases lt_trichotomy (i + m + q * m) (i' + m + q' * m) with h | h | h
    · exfalso
      apply hq2
      by_cases hc : i + m + q * m < i' + m
      · have := hl' (i + m + q * m - i') (by omega)
        rwa [show i' + (i + m + q * m - i') = i + m + q * m by omega] at this
      · have := hq1' (i + m + q * m - (i' + m)) (by omega)
        rwa [show i' + m + (i + m + q * m - (i' + m)) = i + m + q * m by omega] at this
    · exact h
    · exfalso
      apply hq2'
      have := hq1 (i' + m + q' * m - (i + m)) (by omega)
      rwa [show i + m + (i' + m + q' * m - (i + m)) = i' + m + q' * m by omega] at this
  have h1 : q' < q := by
    by_contra hc
    have := Nat.mul_le_mul_right m (not_lt.1 hc)
    omega
  have h2 : (q' + 1) * m ≤ q * m := Nat.mul_le_mul_right m h1
  rw [add_mul, one_mul] at h2
  omega

/-- The surplus credited to window `i` when it is selected. -/
noncomputable def atl_selTerm (m : ℕ) (w z : ℝ) (d y : ℕ → ℝ) (i : ℕ) : ℝ :=
  @ite ℝ (atl_sel m d z i) (Classical.propDecidable _)
    (w * max 0 (min (stockAfterOrder m d y i) z - ∑ j ∈ Finset.range m, d (i + j))) 0

lemma atl_selTerm_nonneg (m : ℕ) (w z : ℝ) (hw : 0 ≤ w) (d y : ℕ → ℝ) (i : ℕ) :
    0 ≤ atl_selTerm m w z d y i := by
  unfold atl_selTerm
  split_ifs
  · exact mul_nonneg hw (le_max_left _ _)
  · exact le_rfl

/-- Pathwise: selected surpluses are covered by expiry in the first `n + m - 1` periods. -/
lemma atl_path (m : ℕ) (hm : 1 ≤ m) (w z : ℝ) (hw : 0 ≤ w) (d y : ℕ → ℝ)
    (hd : ∀ t, 0 ≤ d t) (n : ℕ) :
    ∑ i ∈ Finset.range n, atl_selTerm m w z d y i
      ≤ w * ∑ t ∈ Finset.range (n + m - 1), expiry m d y t := by
  classical
  set J := (Finset.range n).filter (fun i => atl_sel m d z i) with hJ
  have hsum : ∑ i ∈ J, atl_selTerm m w z d y i = ∑ i ∈ Finset.range n, atl_selTerm m w z d y i := by
    rw [hJ]
    apply Finset.sum_filter_of_ne
    intro i _ hne
    by_contra hc
    apply hne
    unfold atl_selTerm
    split_ifs
    rfl
  have hwin : ∀ i ∈ J,
      atl_selTerm m w z d y i ≤ w * ∑ t ∈ Finset.Ico i (i + m), expiry m d y t := by
    intro i hi
    have hs := (Finset.mem_filter.1 hi).2
    unfold atl_selTerm
    rw [if_pos hs]
    · apply mul_le_mul_of_nonneg_left _ hw
      rw [Finset.sum_Ico_eq_sum_range, show i + m - i = m by omega]
      have hwd := atl_window m d y i (fun j _ => hd _)
      have hE : 0 ≤ ∑ j ∈ Finset.range m, expiry m d y (i + j) :=
        Finset.sum_nonneg (fun j _ => atl_expiry_nonneg m d y _)
      exact max_le hE (by linarith [min_le_left (stockAfterOrder m d y i) z])
  have hdisj : (J : Set ℕ).PairwiseDisjoint (fun i => Finset.Ico i (i + m)) := by
    intro i hi i' hi' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht ht'
    rw [Finset.mem_Ico] at ht ht'
    have hi2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
    have hi2' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi')).2
    rcases lt_or_gt_of_ne hne with h | h
    · have := atl_sel_disjoint m d z i i' h hi2 hi2'; omega
    · have := atl_sel_disjoint m d z i' i h hi2' hi2; omega
  rw [← hsum]
  calc ∑ i ∈ J, atl_selTerm m w z d y i
      ≤ ∑ i ∈ J, w * ∑ t ∈ Finset.Ico i (i + m), expiry m d y t := Finset.sum_le_sum hwin
    _ = w * ∑ t ∈ J.biUnion (fun i => Finset.Ico i (i + m)), expiry m d y t := by
        rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    _ ≤ w * ∑ t ∈ Finset.range (n + m - 1), expiry m d y t := by
        apply mul_le_mul_of_nonneg_left _ hw
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          rw [Finset.mem_biUnion] at ht
          obtain ⟨i, hi, ht⟩ := ht
          rw [Finset.mem_Ico] at ht
          have := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
          rw [Finset.mem_range]
          omega
        · intro t _ _
          exact atl_expiry_nonneg m d y t

/-- Pathwise cost bound in `ℝ≥0∞`. -/
lemma atl_path_cost (m : ℕ) (hm : 1 ≤ m) (h p w z : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (hw : 0 ≤ w)
    (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (n : ℕ) :
    ∑ i ∈ Finset.range n, (ENNReal.ofReal (h * max 0 (stockAfterOrder m d y i - d i)
        + p * max 0 (d i - stockAfterOrder m d y i)) + ENNReal.ofReal (atl_selTerm m w z d y i))
      ≤ ∑ t ∈ Finset.range (n + m - 1), ENNReal.ofReal (periodCost m h p w d y t) := by
  have hf : ∀ t, 0 ≤ h * max 0 (stockAfterOrder m d y t - d t)
      + p * max 0 (d t - stockAfterOrder m d y t) :=
    fun t => add_nonneg (mul_nonneg hh (le_max_left _ _)) (mul_nonneg hp (le_max_left _ _))
  have hc : ∀ t, ENNReal.ofReal (periodCost m h p w d y t)
      = ENNReal.ofReal (h * max 0 (stockAfterOrder m d y t - d t)
        + p * max 0 (d t - stockAfterOrder m d y t)) + ENNReal.ofReal (w * expiry m d y t) := by
    intro t
    unfold periodCost
    exact ENNReal.ofReal_add (hf t) (mul_nonneg hw (atl_expiry_nonneg m d y t))
  simp only [hc, Finset.sum_add_distrib]
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => atl_selTerm_nonneg m w z hw d y i),
      ← ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg hw (atl_expiry_nonneg m d y t)),
      ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (atl_path m hm w z hw d y hd n)

/-! ## The one-period cost `g` and the shortfall `ψ` -/

lemma atl_int_mis (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p s : ℝ) :
    Integrable (fun x : ℝ => h * max 0 (s - x) + p * max 0 (x - s)) μ := by
  have h1 : Integrable (fun x : ℝ => max 0 (s - x)) μ := by
    have := ((integrable_const s).sub hint).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  have h2 : Integrable (fun x : ℝ => max 0 (x - s)) μ := by
    have := (hint.sub (integrable_const s)).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  exact (h1.const_mul h).add (h2.const_mul p)

/-- Right subgradient of `g` at `s`. -/
lemma atl_g_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s y : ℝ) (_hsy : s ≤ y) :
    mismatch μ h p s + (y - s) * ((p + h) * (μ (Set.Iic s)).toReal - p) ≤ mismatch μ h p y := by
  unfold mismatch
  have hI : Integrable (fun x => (Set.Iic s).indicator (fun _ => (y - s) * (p + h)) x) μ :=
    (integrable_const _).indicator measurableSet_Iic
  have hpt : ∀ x, h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iic s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p
        ≤ h * max 0 (y - x) + p * max 0 (x - y) := by
    intro x
    have a1 := mul_le_mul_of_nonneg_left (le_max_right 0 (y - x)) hh
    have a2 := mul_nonneg hp (le_max_left 0 (x - y))
    have a3 := mul_le_mul_of_nonneg_left (le_max_right 0 (x - y)) hp
    have a4 := mul_nonneg hh (le_max_left 0 (y - x))
    by_cases hx : x ≤ s
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic s from hx),
        max_eq_right (by linarith : (0 : ℝ) ≤ s - x), max_eq_left (by linarith : x - s ≤ 0)]
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic s from hx),
        max_eq_left (by linarith [not_le.1 hx] : s - x ≤ 0),
        max_eq_right (by linarith [not_le.1 hx] : (0 : ℝ) ≤ x - s)]
      linarith
  have hmono : ∫ x, (h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iic s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p) ∂μ
        ≤ ∫ x, (h * max 0 (y - x) + p * max 0 (x - y)) ∂μ :=
    integral_mono (((atl_int_mis μ hint h p s).add hI).sub (integrable_const ((y - s) * p)))
      (atl_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (atl_int_mis μ hint h p s) hI,
    integral_indicator_const _ measurableSet_Iic, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · linarith
  · exact (atl_int_mis μ hint h p s).add hI
  · exact integrable_const _

/-- Left subgradient of `g` at `s`. -/
lemma atl_g_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s y : ℝ) (_hys : y ≤ s) :
    mismatch μ h p s + (y - s) * ((p + h) * (μ (Set.Iio s)).toReal - p) ≤ mismatch μ h p y := by
  unfold mismatch
  have hI : Integrable (fun x => (Set.Iio s).indicator (fun _ => (y - s) * (p + h)) x) μ :=
    (integrable_const _).indicator measurableSet_Iio
  have hpt : ∀ x, h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iio s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p
        ≤ h * max 0 (y - x) + p * max 0 (x - y) := by
    intro x
    have a1 := mul_le_mul_of_nonneg_left (le_max_right 0 (y - x)) hh
    have a2 := mul_nonneg hp (le_max_left 0 (x - y))
    have a3 := mul_le_mul_of_nonneg_left (le_max_right 0 (x - y)) hp
    have a4 := mul_nonneg hh (le_max_left 0 (y - x))
    by_cases hx : x < s
    · rw [Set.indicator_of_mem (show x ∈ Set.Iio s from hx),
        max_eq_right (by linarith : (0 : ℝ) ≤ s - x), max_eq_left (by linarith : x - s ≤ 0)]
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iio s from hx),
        max_eq_left (by linarith [not_lt.1 hx] : s - x ≤ 0),
        max_eq_right (by linarith [not_lt.1 hx] : (0 : ℝ) ≤ x - s)]
      linarith
  have hmono : ∫ x, (h * max 0 (s - x) + p * max 0 (x - s)
      + (Set.Iio s).indicator (fun _ => (y - s) * (p + h)) x - (y - s) * p) ∂μ
        ≤ ∫ x, (h * max 0 (y - x) + p * max 0 (x - y)) ∂μ :=
    integral_mono (((atl_int_mis μ hint h p s).add hI).sub (integrable_const ((y - s) * p)))
      (atl_int_mis μ hint h p y) hpt
  rw [integral_sub, integral_add (atl_int_mis μ hint h p s) hI,
    integral_indicator_const _ measurableSet_Iio, integral_const, probReal_univ, smul_eq_mul,
    smul_eq_mul, one_mul, measureReal_def] at hmono
  · linarith
  · exact (atl_int_mis μ hint h p s).add hI
  · exact integrable_const _

/-- The newsvendor target meets the critical fractile: `p / (p + h) ≤ F(z*)`. -/
theorem atl_cdf_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (h p : ℝ) (hh : 0 < h)
    (hp : 0 < p) : p / (p + h) ≤ (μ (Set.Iic (nvTarget μ h p))).toReal := by
  have hρ1 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hcdf : ∀ y, (μ (Set.Iic y)).toReal = cdf μ y := fun y => by
    rw [cdf_eq_real, measureReal_def]
  have hne : {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal}.Nonempty := by
    obtain ⟨y, hy1, hy2⟩ :=
      (((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hρ1)).and (eventually_ge_atTop 0)).exists
    exact ⟨y, hy2, by rw [hcdf]; exact hy1.le⟩
  unfold nvTarget
  set z := sInf {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal}
  have hrc : Tendsto (cdf μ) (𝓝[>] z) (𝓝 (cdf μ z)) :=
    ((cdf μ).right_continuous z).tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hev : ∀ᶠ y in 𝓝[>] z, p / (p + h) ≤ cdf μ y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt hne hy
    rw [← hcdf]
    exact ha.2.trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.Iic_subset_Iic.2 hay.le)))
  rw [hcdf]
  exact ge_of_tendsto hrc hev

/-- `g(min y z*) ≤ g(y)`. -/
lemma atl_mis_min (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (y : ℝ) :
    mismatch μ h p (min y (nvTarget μ h p)) ≤ mismatch μ h p y := by
  rcases le_total y (nvTarget μ h p) with hy | hy
  · rw [min_eq_left hy]
  · rw [min_eq_right hy]
    have h1 := atl_g_right μ hint h p hh.le hp.le (nvTarget μ h p) y hy
    have h2 := mul_le_mul_of_nonneg_left (atl_cdf_ge μ h p hh hp) (by linarith : (0 : ℝ) ≤ p + h)
    have e : (p + h) * (p / (p + h)) = p := by field_simp
    have h3 := mul_nonneg (sub_nonneg.2 hy)
      (by linarith : (0 : ℝ) ≤ (p + h) * (μ (Set.Iic (nvTarget μ h p))).toReal - p)
    linarith

lemma atl_max0_lip (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0

/-- `g` is Lipschitz with constant `h + p`. -/
lemma atl_mis_lip (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s t : ℝ) :
    |mismatch μ h p s - mismatch μ h p t| ≤ (h + p) * |s - t| := by
  unfold mismatch
  rw [← integral_sub (atl_int_mis μ hint h p s) (atl_int_mis μ hint h p t)]
  have hb : ∀ x : ℝ, |h * max 0 (s - x) + p * max 0 (x - s)
      - (h * max 0 (t - x) + p * max 0 (x - t))| ≤ (h + p) * |s - t| := by
    intro x
    have k1 := atl_max0_lip (s - x) (t - x)
    have k2 := atl_max0_lip (x - s) (x - t)
    have e1 : (s - x) - (t - x) = s - t := by ring
    have e2 : (x - s) - (x - t) = -(s - t) := by ring
    rw [e1] at k1
    rw [e2, abs_neg] at k2
    have e3 : h * max 0 (s - x) + p * max 0 (x - s) - (h * max 0 (t - x) + p * max 0 (x - t)) =
        h * (max 0 (s - x) - max 0 (t - x)) + p * (max 0 (x - s) - max 0 (x - t)) := by ring
    rw [e3]
    calc _ ≤ |h * (max 0 (s - x) - max 0 (t - x))| + |p * (max 0 (x - s) - max 0 (x - t))| :=
          abs_add_le _ _
      _ = h * |max 0 (s - x) - max 0 (t - x)| + p * |max 0 (x - s) - max 0 (x - t)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hp]
      _ ≤ h * |s - t| + p * |s - t| := by gcongr
      _ = (h + p) * |s - t| := by ring
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := (h + p) * |s - t|)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  rw [Real.norm_eq_abs] at this
  simpa using this

lemma atl_mis_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) : Continuous (fun s => mismatch μ h p s) :=
  (LipschitzWith.of_dist_le' (K := h + p) (fun s t => by
    simpa only [Real.dist_eq] using atl_mis_lip μ hint h p hh hp s t)).continuous

/-- `(y - Z)⁺` is integrable when `Z ≥ 0` almost surely. -/
lemma atl_int_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) (y : ℝ) :
    Integrable (fun ω => max 0 (y - Z ω)) P := by
  refine Integrable.of_bound (measurable_const.max (measurable_const.sub hZ)).aestronglyMeasurable
    |y| ?_
  filter_upwards [hZ0] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (by linarith [le_abs_self y])

/-- Right subgradient of `ψ(y) = E(y - Z)⁺` at `s`. -/
lemma atl_psi_right {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) (s y : ℝ) (_hsy : s ≤ y) :
    ∫ ω, max 0 (s - Z ω) ∂P + (y - s) * (P {ω | Z ω ≤ s}).toReal
      ≤ ∫ ω, max 0 (y - Z ω) ∂P := by
  have hset : MeasurableSet {ω | Z ω ≤ s} := measurableSet_le hZ measurable_const
  have hI : Integrable (fun ω => Set.indicator {ω | Z ω ≤ s} (fun _ => y - s) ω) P :=
    (integrable_const _).indicator hset
  have hpt : ∀ ω, max 0 (s - Z ω) + Set.indicator {ω | Z ω ≤ s} (fun _ => y - s) ω
      ≤ max 0 (y - Z ω) := by
    intro ω
    by_cases hz : Z ω ≤ s
    · rw [Set.indicator_of_mem (show ω ∈ {ω | Z ω ≤ s} from hz),
        max_eq_right (by linarith : (0 : ℝ) ≤ s - Z ω)]
      linarith [le_max_right 0 (y - Z ω)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | Z ω ≤ s} from hz),
        max_eq_left (by linarith [not_le.1 hz] : s - Z ω ≤ 0)]
      linarith [le_max_left 0 (y - Z ω)]
  have hmono : ∫ ω, (max 0 (s - Z ω) + Set.indicator {ω | Z ω ≤ s} (fun _ => y - s) ω) ∂P
      ≤ ∫ ω, max 0 (y - Z ω) ∂P :=
    integral_mono ((atl_int_pos P Z hZ hZ0 s).add hI) (atl_int_pos P Z hZ hZ0 y) hpt
  rw [integral_add (atl_int_pos P Z hZ hZ0 s) hI, integral_indicator_const _ hset, smul_eq_mul,
    measureReal_def] at hmono
  linarith

/-- Left subgradient of `ψ` at `s`. -/
lemma atl_psi_left {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) (s y : ℝ) (_hys : y ≤ s) :
    ∫ ω, max 0 (s - Z ω) ∂P + (y - s) * (P {ω | Z ω < s}).toReal
      ≤ ∫ ω, max 0 (y - Z ω) ∂P := by
  have hset : MeasurableSet {ω | Z ω < s} := measurableSet_lt hZ measurable_const
  have hI : Integrable (fun ω => Set.indicator {ω | Z ω < s} (fun _ => y - s) ω) P :=
    (integrable_const _).indicator hset
  have hpt : ∀ ω, max 0 (s - Z ω) + Set.indicator {ω | Z ω < s} (fun _ => y - s) ω
      ≤ max 0 (y - Z ω) := by
    intro ω
    by_cases hz : Z ω < s
    · rw [Set.indicator_of_mem (show ω ∈ {ω | Z ω < s} from hz),
        max_eq_right (by linarith : (0 : ℝ) ≤ s - Z ω)]
      linarith [le_max_right 0 (y - Z ω)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | Z ω < s} from hz),
        max_eq_left (by linarith [not_lt.1 hz] : s - Z ω ≤ 0)]
      linarith [le_max_left 0 (y - Z ω)]
  have hmono : ∫ ω, (max 0 (s - Z ω) + Set.indicator {ω | Z ω < s} (fun _ => y - s) ω) ∂P
      ≤ ∫ ω, max 0 (y - Z ω) ∂P :=
    integral_mono ((atl_int_pos P Z hZ hZ0 s).add hI) (atl_int_pos P Z hZ hZ0 y) hpt
  rw [integral_add (atl_int_pos P Z hZ hZ0 s) hI, integral_indicator_const _ hset, smul_eq_mul,
    measureReal_def] at hmono
  linarith

/-- `ν (Iic (s - 1/(n+1))) → ν (Iio s)`. -/
lemma atl_tendsto_Iio (ν : Measure ℝ) [IsFiniteMeasure ν] (s : ℝ) :
    Tendsto (fun n : ℕ => (ν (Set.Iic (s - 1 / ((n : ℝ) + 1)))).toReal) atTop
      (𝓝 (ν (Set.Iio s)).toReal) := by
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hU : Set.Iio s = ⋃ n : ℕ, Set.Iic (s - 1 / ((n : ℝ) + 1)) := by
    ext y
    simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      linarith [hpos n]
  have hmono : Monotone (fun n : ℕ => Set.Iic (s - 1 / ((n : ℝ) + 1))) := by
    intro a b hab
    apply Set.Iic_subset_Iic.2
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      linarith
    have : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hab'
    linarith
  have h1 := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [← hU] at h1
  exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp h1

/-- The adjusted objective `φ(y) = g(y) + c E(y - Z)⁺` is minimized over `[0, ∞)` at the
smallest root `s` of its right slope. -/
lemma atl_phi_min (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : Measurable Z) (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω)
    (c : ℝ) (hc : 0 ≤ c) (s : ℝ)
    (hs : s = sInf {s : ℝ | 0 ≤ s ∧ p ≤ (p + h) * (μ (Set.Iic s)).toReal +
      c * (P {ω | Z ω ≤ s}).toReal})
    (y : ℝ) (hy : 0 ≤ y) :
    mismatch μ h p s + c * ∫ ω, max 0 (s - Z ω) ∂P
      ≤ mismatch μ h p y + c * ∫ ω, max 0 (y - Z ω) ∂P := by
  set A := {s : ℝ | 0 ≤ s ∧ p ≤ (p + h) * (μ (Set.Iic s)).toReal +
      c * (P {ω | Z ω ≤ s}).toReal} with hA
  have hbdd : BddBelow A := ⟨0, fun a ha => ha.1⟩
  have hne : A.Nonempty := by
    refine ⟨nvTarget μ h p, Real.sInf_nonneg (fun a ha => ha.1), ?_⟩
    have h2 := mul_le_mul_of_nonneg_left (atl_cdf_ge μ h p hh hp) (by linarith : (0 : ℝ) ≤ p + h)
    have e : (p + h) * (p / (p + h)) = p := by field_simp
    have h3 : 0 ≤ c * (P {ω | Z ω ≤ nvTarget μ h p}).toReal :=
      mul_nonneg hc ENNReal.toReal_nonneg
    linarith
  -- right continuity: `s ∈ A`
  have hsA : p ≤ (p + h) * (μ (Set.Iic s)).toReal + c * (P {ω | Z ω ≤ s}).toReal := by
    have : IsProbabilityMeasure (P.map Z) := Measure.isProbabilityMeasure_map hZ.aemeasurable
    have hcdf : ∀ x, (μ (Set.Iic x)).toReal = cdf μ x := fun x => by
      rw [cdf_eq_real, measureReal_def]
    have hcdfZ : ∀ x, (P {ω | Z ω ≤ x}).toReal = cdf (P.map Z) x := fun x => by
      rw [cdf_eq_real, measureReal_def, Measure.map_apply hZ measurableSet_Iic]
      rfl
    have hGc : ContinuousWithinAt (fun x => (p + h) * cdf μ x + c * cdf (P.map Z) x)
        (Set.Ici s) s :=
      (continuousWithinAt_const.mul ((cdf μ).right_continuous s)).add
        (continuousWithinAt_const.mul ((cdf (P.map Z)).right_continuous s))
    have hrc := hGc.tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    have hev : ∀ᶠ x in 𝓝[>] s, p ≤ (p + h) * cdf μ x + c * cdf (P.map Z) x := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : sInf A < x := by rw [← hs]; exact hx
      obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hne hx'
      have h1 := ha.2
      rw [hcdf, hcdfZ] at h1
      have m1 := mul_le_mul_of_nonneg_left ((cdf μ).mono hax.le) (by linarith : (0 : ℝ) ≤ p + h)
      have m2 := mul_le_mul_of_nonneg_left ((cdf (P.map Z)).mono hax.le) hc
      linarith
    have := ge_of_tendsto hrc hev
    rw [hcdf, hcdfZ]
    exact this
  rcases le_or_gt s y with hsy | hys
  · have h1 := atl_g_right μ hint h p hh.le hp.le s y hsy
    have h2 := mul_le_mul_of_nonneg_left (atl_psi_right P Z hZ hZ0 s y hsy) hc
    have h3 := mul_nonneg (sub_nonneg.2 hsy) (by linarith : (0 : ℝ) ≤
      (p + h) * (μ (Set.Iic s)).toReal + c * (P {ω | Z ω ≤ s}).toReal - p)
    linarith
  · -- `y < s`, so `s > 0` and the left slope is nonpositive
    have hs_pos : 0 < s := lt_of_le_of_lt hy hys
    have hL : (p + h) * (μ (Set.Iio s)).toReal + c * (P {ω | Z ω < s}).toReal ≤ p := by
      have : IsProbabilityMeasure (P.map Z) := Measure.isProbabilityMeasure_map hZ.aemeasurable
      have t1 := atl_tendsto_Iio μ s
      have t2 := atl_tendsto_Iio (P.map Z) s
      have eZ : ∀ x, (P.map Z (Set.Iic x)).toReal = (P {ω | Z ω ≤ x}).toReal := fun x => by
        rw [Measure.map_apply hZ measurableSet_Iic]; rfl
      have eZ' : (P.map Z (Set.Iio s)).toReal = (P {ω | Z ω < s}).toReal := by
        rw [Measure.map_apply hZ measurableSet_Iio]; rfl
      simp only [eZ] at t2
      rw [eZ'] at t2
      have t3 := (t1.const_mul (p + h)).add (t2.const_mul c)
      refine le_of_tendsto t3 ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hs_pos
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hun0 : 0 ≤ s - 1 / ((n : ℝ) + 1) := by linarith
      have hnot : s - 1 / ((n : ℝ) + 1) ∉ A := fun hmem => by
        have := csInf_le hbdd hmem
        rw [← hs] at this
        linarith
      rw [hA, Set.mem_ofPred_eq, not_and, not_le] at hnot
      exact (hnot hun0).le
    have h1 := atl_g_left μ hint h p hh.le hp.le s y hys.le
    have h2 := mul_le_mul_of_nonneg_left (atl_psi_left P Z hZ hZ0 s y hys.le) hc
    have h3 := mul_nonneg_of_nonpos_of_nonpos (by linarith : y - s ≤ 0) (by linarith : (p + h) *
      (μ (Set.Iio s)).toReal + c * (P {ω | Z ω < s}).toReal - p ≤ 0)
    linarith

/-! ## The weight `λ` and the limit -/

/-- `λ(q) = (1 - q) / (1 - q^m)` is nonincreasing: `λ(ρ) ≤ λ(r)` for `0 ≤ r ≤ ρ < 1`. -/
lemma atl_lam_mono (m : ℕ) (hm : 1 ≤ m) (r ρ : ℝ) (hr0 : 0 ≤ r) (hrρ : r ≤ ρ) (hρ1 : ρ < 1) :
    (1 - ρ) / (1 - ρ ^ m) ≤ (1 - r ^ m)⁻¹ * (1 - r) := by
  have e1 : 1 - ρ ^ m = (1 - ρ) * ∑ i ∈ Finset.range m, ρ ^ i := (mul_neg_geom_sum ρ m).symm
  have e2 : 1 - r ^ m = (1 - r) * ∑ i ∈ Finset.range m, r ^ i := (mul_neg_geom_sum r m).symm
  have hSr : 1 ≤ ∑ i ∈ Finset.range m, r ^ i := by
    calc (1 : ℝ) = r ^ 0 := by simp
      _ ≤ ∑ i ∈ Finset.range m, r ^ i :=
          Finset.single_le_sum (fun i _ => pow_nonneg hr0 i) (Finset.mem_range.2 (by omega))
  have hSle : ∑ i ∈ Finset.range m, r ^ i ≤ ∑ i ∈ Finset.range m, ρ ^ i :=
    Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ hr0 hrρ i)
  have h1r : 0 < 1 - r := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  rw [e1, e2]
  calc (1 - ρ) / ((1 - ρ) * ∑ i ∈ Finset.range m, ρ ^ i)
      = 1 / ∑ i ∈ Finset.range m, ρ ^ i := by field_simp
    _ ≤ 1 / ∑ i ∈ Finset.range m, r ^ i := one_div_le_one_div_of_le (by linarith) hSle
    _ = ((1 - r) * ∑ i ∈ Finset.range m, r ^ i)⁻¹ * (1 - r) := by field_simp

/-- `λ ≤ ∑_q a^{qm} (1 - a)` for `a = P(low) ≤ ρ`. -/
lemma atl_geom (a b : ℝ≥0∞) (m : ℕ) (hm : 1 ≤ m) (ρ : ℝ) (hρ1 : ρ < 1) (ha : a.toReal ≤ ρ)
    (ha' : a ≠ ∞) (hb : b = 1 - a) :
    ENNReal.ofReal ((1 - ρ) / (1 - ρ ^ m)) ≤ ∑' q : ℕ, a ^ (q * m) * b := by
  set r := a.toReal with hr
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr1 : r < 1 := lt_of_le_of_lt ha hρ1
  have har : a = ENNReal.ofReal r := (ENNReal.ofReal_toReal ha').symm
  have hrm : r ^ m < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hsum : ∑' q : ℕ, a ^ (q * m) * b = (1 - a ^ m)⁻¹ * b := by
    rw [ENNReal.tsum_mul_right, ← ENNReal.tsum_geometric]
    congr 2
    funext q
    rw [← pow_mul, mul_comm]
  have hval : (1 - a ^ m)⁻¹ * b = ENNReal.ofReal ((1 - r ^ m)⁻¹ * (1 - r)) := by
    rw [hb, har, ← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (pow_nonneg hr0 m), ← ENNReal.ofReal_sub _ hr0,
      ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by
        have : 0 < 1 - r ^ m := by linarith
        positivity)]
  rw [hsum, hval]
  exact ENNReal.ofReal_le_ofReal (atl_lam_mono m hm r ρ hr0 ha hρ1)

/-- If `n c ≤ u (n + m - 1)` for all `n`, then `c ≤ limsup N⁻¹ u N`. -/
lemma atl_limsup (u : ℕ → ℝ≥0∞) (c : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hu : ∀ n : ℕ, (n : ℝ≥0∞) * ENNReal.ofReal c ≤ u (n + m - 1)) :
    ENNReal.ofReal c ≤ limsup (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * u N) atTop := by
  set l : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (((N : ℝ) + 1 - m) / N * c) with hl
  have hlim : Tendsto l atTop (𝓝 (ENNReal.ofReal c)) := by
    apply ENNReal.tendsto_ofReal
    have h1 : Tendsto (fun N : ℕ => (1 - (m : ℝ)) / N) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h2 : Tendsto (fun N : ℕ => (1 + (1 - (m : ℝ)) / N) * c) atTop (𝓝 ((1 + 0) * c)) :=
      (tendsto_const_nhds.add h1).mul_const c
    rw [add_zero, one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    field_simp
    ring
  have hle : ∀ᶠ N in atTop, l N ≤ (N : ℝ≥0∞)⁻¹ * u N := by
    filter_upwards [eventually_ge_atTop m] with N hN
    have h := hu (N + 1 - m)
    rw [show N + 1 - m + m - 1 = N by omega] at h
    have hN0 : (0 : ℝ) < N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      linarith
    have e1 : ((N : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((N : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hN0, ENNReal.ofReal_natCast]
    have e2 : ((N + 1 - m : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((N : ℝ) + 1 - m) := by
      rw [← ENNReal.ofReal_natCast]
      congr 1
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hnn : (0 : ℝ) ≤ (N : ℝ) + 1 - m := by
      have : (m : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    calc l N = (N : ℝ≥0∞)⁻¹ * (((N + 1 - m : ℕ) : ℝ≥0∞) * ENNReal.ofReal c) := by
          rw [e1, e2, ← ENNReal.ofReal_mul hnn, ← ENNReal.ofReal_mul (by positivity)]
          simp only [hl]
          congr 1
          rw [div_eq_mul_inv]
          ring
      _ ≤ (N : ℝ≥0∞)⁻¹ * u N := by gcongr
  calc ENNReal.ofReal c = limsup l atTop := hlim.limsup_eq.symm
    _ ≤ limsup (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * u N) atTop := limsup_le_limsup hle


/-! ## Demand environments: nonnegativity, products, independence of future demands -/

lemma atl_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

/-- The demands of an environment are almost surely nonnegative. -/
lemma atl_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  have h1 : S.P (S.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := S.P) (atl_D_meas S t) (measurableSet_Iio (a := (0 : ℝ)))
    rw [S.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

/-- `μ(D < z*) ≤ p / (p + h)`. -/
lemma atl_Iio_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) :
    (μ (Set.Iio (nvTarget μ h p))).toReal ≤ p / (p + h) := by
  have hlow : ∀ y, y < nvTarget μ h p → μ (Set.Iic y) ≤ ENNReal.ofReal (p / (p + h)) := by
    intro y hy
    rcases lt_or_ge y 0 with hy0 | hy0
    · calc μ (Set.Iic y) ≤ μ (Set.Iio 0) := measure_mono (Set.Iic_subset_Iio.2 hy0)
        _ = 0 := hμ
        _ ≤ _ := zero_le
    · rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Iic y))]
      apply ENNReal.ofReal_le_ofReal
      by_contra hcon
      have hmem : y ∈ {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal} :=
        ⟨hy0, (not_le.1 hcon).le⟩
      have hzy : nvTarget μ h p ≤ y := csInf_le ⟨0, fun a ha => ha.1⟩ hmem
      linarith
  have hIio : μ (Set.Iio (nvTarget μ h p)) ≤ ENNReal.ofReal (p / (p + h)) := by
    have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hU : Set.Iio (nvTarget μ h p)
        = ⋃ n : ℕ, Set.Iic (nvTarget μ h p - 1 / ((n : ℝ) + 1)) := by
      ext y
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        linarith [hpos n]
    have hmono : Monotone (fun n : ℕ => Set.Iic (nvTarget μ h p - 1 / ((n : ℝ) + 1))) := by
      intro a b hab
      apply Set.Iic_subset_Iic.2
      have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        linarith
      have : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hab'
      linarith
    rw [hU, hmono.measure_iUnion]
    exact iSup_le fun n => hlow _ (by linarith [hpos n])
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hp.le (by linarith)) hIio

/-- Boxes of consecutive demands: measurability and product formula. -/
theorem atl_box {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (A : ℕ → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    MeasurableSet[F n] {ω | ∀ i < n, D i ω ∈ A i} ∧
      P {ω | ∀ i < n, D i ω ∈ A i} = ∏ i ∈ Finset.range n, μ (A i) := by
  induction n with
  | zero =>
    have e : {ω : Ω | ∀ i < 0, D i ω ∈ A i} = Set.univ := by
      ext ω; simp
    rw [e]
    exact ⟨MeasurableSet.univ, by simp⟩
  | succ n ih =>
    have hset : {ω | ∀ i < n + 1, D i ω ∈ A i} = D n ⁻¹' A n ∩ {ω | ∀ i < n, D i ω ∈ A i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hω
        exact ⟨hω n (by omega), fun i hi => hω i (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h2 i hi
        · exact h1
    rw [hset]
    refine ⟨(hDF n (hA n)).inter (hFmono (Nat.le_succ n) _ ih.1), ?_⟩
    have hDm : Measurable (D n) := (hDF n).mono (hFle (n + 1)) le_rfl
    have hc : MeasurableSet[MeasurableSpace.comap (D n) inferInstance] (D n ⁻¹' A n) :=
      ⟨A n, hA n, rfl⟩
    rw [(Indep_iff _ _ _).1 (hind n) _ _ hc ih.1, ih.2, Finset.prod_range_succ,
      ← Measure.map_apply hDm (hA n), hlaw n, mul_comm]

/-- The first `L` demands have law `μ^L`. -/
theorem atl_law_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (L : ℕ) :
    P.map (fun ω (i : Fin L) => D i ω) = Measure.pi (fun _ : Fin L => μ) := by
  have hDm : ∀ n, Measurable (D n) := fun n => (hDF n).mono (hFle (n + 1)) le_rfl
  have hV : Measurable (fun ω (i : Fin L) => D i ω) := measurable_pi_lambda _ (fun i => hDm i)
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply hV (MeasurableSet.univ_pi hs)]
  set A : ℕ → Set ℝ := fun i => if h : i < L then s ⟨i, h⟩ else Set.univ with hA_def
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    simp only [hA_def]
    split_ifs with h
    · exact hs _
    · exact MeasurableSet.univ
  have hpre : (fun ω (i : Fin L) => D i ω) ⁻¹' Set.univ.pi s = {ω | ∀ i < L, D i ω ∈ A i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, hA_def]
    constructor
    · intro hω i hi
      rw [dif_pos hi]
      exact hω ⟨i, hi⟩
    · intro hω i
      have := hω i i.isLt
      rwa [dif_pos i.isLt] at this
  rw [hpre, (atl_box P μ F hFmono D hDF hFle hind hlaw A hA L).2,
    ← Fin.prod_univ_eq_prod_range (fun i => μ (A i)) L]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [hA_def, dif_pos i.isLt]

/-- The demands `D_k, ..., D_{k+L-1}` have law `μ^L` in every environment. -/
lemma atl_law_block {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k L : ℕ) :
    S.P.map (fun ω (j : Fin L) => S.D (k + j) ω) = Measure.pi (fun _ : Fin L => μ) :=
  atl_law_pi S.P μ (fun n => S.𝓕 (k + n)) (fun a b hab => S.𝓕.mono (by omega))
    (fun n => S.D (k + n)) (fun n => (S.meas (k + n)).mono (S.𝓕.mono (by omega)) le_rfl)
    (fun n => S.𝓕.le _) (fun n => S.indep (k + n)) (fun n => S.law (k + n)) L

/-- `P(D_k, ..., D_{k+r-1} < z) = μ(D < z)^r`. -/
lemma atl_box_low {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k r : ℕ)
    (z : ℝ) : S.P {ω | ∀ j < r, S.D (k + j) ω < z} = μ (Set.Iio z) ^ r := by
  have := (atl_box S.P μ (fun n => S.𝓕 (k + n)) (fun a b hab => S.𝓕.mono (by omega))
    (fun n => S.D (k + n)) (fun n => (S.meas (k + n)).mono (S.𝓕.mono (by omega)) le_rfl)
    (fun n => S.𝓕.le _) (fun n => S.indep (k + n)) (fun n => S.law (k + n))
    (fun _ => Set.Iio z) (fun _ => measurableSet_Iio) r).2
  simpa [Finset.prod_const, Finset.card_range] using this

/-- `{D_k < z, …, D_{k+M-1} < z} ∈ 𝓕_{k+M}`. -/
theorem atl_A_meas {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (k M : ℕ) :
    MeasurableSet[S.𝓕 (k + M)] {ω | ∀ i < M, S.D (k + i) ω < z} := by
  have hset : {ω | ∀ i < M, S.D (k + i) ω < z} =
      ⋂ i ∈ Finset.range M, S.D (k + i) ⁻¹' Set.Iio z := by
    ext ω; simp
  rw [hset]
  refine Finset.measurableSet_biInter _ (fun i hi => ?_)
  have hi' : i < M := Finset.mem_range.1 hi
  exact S.𝓕.mono (by omega) _ ((S.meas (k + i)) measurableSet_Iio)

/-- If `A ⊥ B` and `C ⊥ (A ⊔ B)`, then `(C ⊔ A) ⊥ B`. -/
theorem atl_indep_sup {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (A B C : MeasurableSpace Ω) (hA : A ≤ mΩ) (hB : B ≤ mΩ)
    (hC : C ≤ mΩ) (hAB : Indep A B P) (hCAB : Indep C (A ⊔ B) P) : Indep (C ⊔ A) B P := by
  set p1 : Set (Set Ω) :=
    {u | ∃ a c, MeasurableSet[A] a ∧ MeasurableSet[C] c ∧ u = a ∩ c} with hp1_def
  have hp1 : IsPiSystem p1 := by
    rintro _ ⟨a1, c1, ha1, hc1, rfl⟩ _ ⟨a2, c2, ha2, hc2, rfl⟩ _
    refine ⟨a1 ∩ a2, c1 ∩ c2, ha1.inter ha2, hc1.inter hc2, ?_⟩
    ext x; simp only [Set.mem_inter_iff]; tauto
  have hgen : C ⊔ A = MeasurableSpace.generateFrom p1 := by
    apply le_antisymm
    · refine sup_le (fun c hc => ?_) (fun a ha => ?_)
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, c, MeasurableSet.univ, hc, (Set.univ_inter c).symm⟩
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨a, Set.univ, ha, MeasurableSet.univ, (Set.inter_univ a).symm⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨a, c, ha, hc, rfl⟩
      exact MeasurableSet.inter ((le_sup_right : A ≤ C ⊔ A) a ha)
        ((le_sup_left : C ≤ C ⊔ A) c hc)
  refine IndepSets.indep (sup_le hC hA) hB hp1 (@MeasurableSpace.isPiSystem_measurableSet Ω B)
    hgen (@MeasurableSpace.generateFrom_measurableSet Ω B).symm ?_
  rw [IndepSets_iff]
  rintro _ b ⟨a, c, ha, hc, rfl⟩ hb
  have hab : MeasurableSet[A ⊔ B] (a ∩ b) :=
    MeasurableSet.inter ((le_sup_left : A ≤ A ⊔ B) a ha) ((le_sup_right : B ≤ A ⊔ B) b hb)
  have h1 := (Indep_iff _ _ _).1 hCAB c (a ∩ b) hc hab
  have h2 := (Indep_iff _ _ _).1 hCAB c a hc ((le_sup_left : A ≤ A ⊔ B) a ha)
  have h3 := (Indep_iff _ _ _).1 hAB a b ha hb
  calc P (a ∩ c ∩ b) = P (c ∩ (a ∩ b)) := by
        congr 1; ext x; simp only [Set.mem_inter_iff]; tauto
    _ = P c * P (a ∩ b) := h1
    _ = P c * (P a * P b) := by rw [h3]
    _ = P (c ∩ a) * P b := by rw [h2, mul_assoc]
    _ = P (a ∩ c) * P b := by rw [Set.inter_comm]

/-- The σ-algebra of the demands `D_k, ..., D_{k+n-1}`. -/
@[instance_reducible]
noncomputable def atl_G {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) : MeasurableSpace S.Ω :=
  ⨆ i ∈ Finset.range n, MeasurableSpace.comap (S.D (k + i)) inferInstance

lemma atl_G_meas {μ : Measure ℝ} (S : DemandEnv μ) (k n i : ℕ) (hi : i < n) :
    Measurable[atl_G S k n] (S.D (k + i)) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Finset.range n) =>
    MeasurableSpace.comap (S.D (k + j)) inferInstance) i (Finset.mem_range.2 hi))

lemma atl_G_le_F {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) : atl_G S k n ≤ S.𝓕 (k + n) := by
  refine iSup₂_le (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  exact (S.meas _).comap_le.trans (S.𝓕.mono (by omega))

lemma atl_G_le {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) : atl_G S k n ≤ S.mΩ :=
  (atl_G_le_F S k n).trans (S.𝓕.le _)

/-- Future demands are independent of the past: `σ(D_k, ..., D_{k+n-1}) ⊥ 𝓕_k`. -/
lemma atl_G_indep {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) :
    Indep (atl_G S k n) (S.𝓕 k) S.P := by
  induction n with
  | zero =>
    have e : atl_G S k 0 = ⊥ := by simp [atl_G]
    rw [e]; exact indep_bot_left _
  | succ n ih =>
    have e : atl_G S k (n + 1) =
        MeasurableSpace.comap (S.D (k + n)) inferInstance ⊔ atl_G S k n := by
      simp only [atl_G, Finset.range_add_one, Finset.iSup_insert]
    rw [e]
    have hB : S.𝓕 k ≤ S.𝓕 (k + n) := S.𝓕.mono (by omega)
    refine atl_indep_sup _ _ _ (atl_G_le S k n) (S.𝓕.le _) (atl_D_meas S _).comap_le ih ?_
    exact indep_of_indep_of_le_right (S.indep _) (sup_le (atl_G_le_F S k n) hB)

/-- Freezing: if `X ⊥ V`, then `E F(X, V) = E ∫ F(X, v) dP_V(v)`. -/
lemma atl_freeze {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {V : Ω → β} (hX : Measurable X) (hV : Measurable V)
    (hind : IndepFun X V P) (F : ℝ × β → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (X ω, V ω) ∂P = ∫⁻ ω, ∫⁻ v, F (X ω, v) ∂(P.map V) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hV.aemeasurable).1 hind
  calc ∫⁻ ω, F (X ω, V ω) ∂P = ∫⁻ z, F z ∂(P.map (fun ω => (X ω, V ω))) :=
        (lintegral_map hF (hX.prodMk hV)).symm
    _ = ∫⁻ z, F z ∂((P.map X).prod (P.map V)) := by rw [hmap]
    _ = ∫⁻ x, ∫⁻ v, F (x, v) ∂(P.map V) ∂(P.map X) := lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ ω, ∫⁻ v, F (X ω, v) ∂(P.map V) ∂P := lintegral_map hF.lintegral_prod_right' hX

/-! ## Measurability of the dynamics under a policy -/

lemma atl_postOrder_meas (m k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2 k) := by
  unfold postOrder
  by_cases hk : k = m - 1
  · simp only [if_pos hk]
    exact ((measurable_pi_apply k).comp measurable_fst).add (measurable_const.max
      (measurable_snd.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_fst))))
  · simp only [if_neg hk]
    exact (measurable_pi_apply k).comp measurable_fst

lemma atl_leftover_meas (k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => leftover z.1 z.2 k) := by
  unfold leftover
  exact ((measurable_pi_apply k).comp measurable_fst).min (measurable_const.max
    ((Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_fst)).sub
      measurable_snd))

lemma atl_age_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => ageStock m (postOrder m z.1 z.2.1) z.2.2) := by
  have hpo : Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => postOrder m z.1 z.2.1) :=
    measurable_pi_lambda _ (fun j => (atl_postOrder_meas m j).comp
      (measurable_fst.prodMk measurable_snd.fst))
  refine measurable_pi_lambda _ (fun k => ?_)
  simp only [ageStock]
  split_ifs
  · exact (atl_leftover_meas (k + 1)).comp (hpo.prodMk measurable_snd.snd)
  · exact measurable_const

lemma atl_preInv_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m : ℕ) (t : ℕ) :
    Measurable[T.𝓕 t] (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) := by
  induction t with
  | zero => simp only [preInv]; exact measurable_const
  | succ t ih =>
    simp only [preInv]
    have h1 : Measurable[T.𝓕 (t + 1)]
        (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) :=
      ih.mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    have h2 : Measurable[T.𝓕 (t + 1)] (π.y t) :=
      (π.adapted t).mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    exact (atl_age_meas m).comp (h1.prodMk (h2.prodMk (T.meas t)))

/-- Stock after ordering in period `i` on environment `T` under policy `π`. -/
noncomputable def atl_Y {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m i : ℕ) (ω : T.Ω) :
    ℝ :=
  stockAfterOrder m (fun k => T.D k ω) (fun k => π.y k ω) i

lemma atl_Y_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m i : ℕ) :
    Measurable[T.𝓕 i] (atl_Y T π m i) := by
  show Measurable[T.𝓕 i] (fun ω => ∑ k ∈ Finset.range m,
    postOrder m (preInv m (fun k => T.D k ω) (fun k => π.y k ω) i) (π.y i ω) k)
  exact (Finset.measurable_sum _ (fun k _ => atl_postOrder_meas m k)).comp
    ((atl_preInv_meas T π m i).prodMk (π.adapted i))

/-! ## Step C: the one-period cost at the stock after ordering -/

lemma atl_termC (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ) (h p : ℝ)
    (hh : 0 < h) (hp : 0 < p) (m : ℕ) (T : DemandEnv μ) (π : Policy T) (i : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (mismatch μ h p (min (atl_Y T π m i ω) (nvTarget μ h p))) ∂T.P
      ≤ ∫⁻ ω, ENNReal.ofReal (h * max 0 (atl_Y T π m i ω - T.D i ω)
          + p * max 0 (T.D i ω - atl_Y T π m i ω)) ∂T.P := by
  have hY : Measurable[T.𝓕 i] (atl_Y T π m i) := atl_Y_meas T π m i
  have hYm : Measurable (atl_Y T π m i) := hY.mono (T.𝓕.le i) le_rfl
  have hind : IndepFun (atl_Y T π m i) (T.D i) T.P := by
    have h1 : Indep (MeasurableSpace.comap (T.D i) inferInstance)
        (MeasurableSpace.comap (atl_Y T π m i) inferInstance) T.P :=
      indep_of_indep_of_le_right (T.indep i) hY.comap_le
    exact ((IndepFun_iff_Indep _ _ _).2 h1).symm
  have hF : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (h * max 0 (z.1 - z.2) + p * max 0 (z.2 - z.1))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.max
      (measurable_fst.sub measurable_snd))).add (measurable_const.mul (measurable_const.max
      (measurable_snd.sub measurable_fst))))
  have hfr := atl_freeze hYm (atl_D_meas T i) hind _ hF
  rw [T.law i] at hfr
  have hinner : ∀ y : ℝ, ∫⁻ v, ENNReal.ofReal (h * max 0 (y - v) + p * max 0 (v - y)) ∂μ
      = ENNReal.ofReal (mismatch μ h p y) := by
    intro y
    unfold mismatch
    rw [ofReal_integral_eq_lintegral_ofReal (atl_int_mis μ hint h p y)
      (Eventually.of_forall (fun v => add_nonneg (mul_nonneg hh.le (le_max_left _ _))
        (mul_nonneg hp.le (le_max_left _ _))))]
  simp only at hfr
  rw [hfr]
  simp_rw [hinner]
  apply lintegral_mono
  intro ω
  exact ENNReal.ofReal_le_ofReal (atl_mis_min μ hint h p hh hp _)

/-! ## Step D: the selected windows -/

/-- Window `i` is all low. -/
def atl_low {μ : Measure ℝ} (T : DemandEnv μ) (m i : ℕ) (z : ℝ) : Set T.Ω :=
  {ω | ∀ j < m, T.D (i + j) ω < z}

/-- The run of low dates starting at `k` has length `q m`. -/
def atl_run {μ : Measure ℝ} (T : DemandEnv μ) (m k : ℕ) (z : ℝ) (q : ℕ) : Set T.Ω :=
  {ω | (∀ j < q * m, T.D (k + j) ω < z) ∧ ¬ T.D (k + q * m) ω < z}

lemma atl_run_meas {μ : Measure ℝ} (T : DemandEnv μ) (m k : ℕ) (z : ℝ) (q : ℕ) :
    MeasurableSet[atl_G T k (q * m + 1)] (atl_run T m k z q) := by
  have e : atl_run T m k z q = (⋂ j ∈ Finset.range (q * m), T.D (k + j) ⁻¹' Set.Iio z)
      ∩ T.D (k + q * m) ⁻¹' Set.Ici z := by
    ext ω
    simp [atl_run]
  rw [e]
  refine MeasurableSet.inter (Finset.measurableSet_biInter _ (fun j hj => ?_)) ?_
  · exact atl_G_meas T k (q * m + 1) j (by have := Finset.mem_range.1 hj; omega)
      measurableSet_Iio
  · exact atl_G_meas T k (q * m + 1) (q * m) (by omega) measurableSet_Ici

lemma atl_run_prob {μ : Measure ℝ} [IsProbabilityMeasure μ] (T : DemandEnv μ) (m k : ℕ) (z : ℝ)
    (q : ℕ) : T.P (atl_run T m k z q) = μ (Set.Iio z) ^ (q * m) * μ (Set.Ici z) := by
  have hset : atl_run T m k z q
      = T.D (k + q * m) ⁻¹' Set.Ici z ∩ {ω | ∀ j < q * m, T.D (k + j) ω < z} := by
    ext ω
    simp only [atl_run, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici,
      not_lt]
    exact and_comm
  rw [hset, (Indep_iff _ _ _).1 (T.indep (k + q * m)) _ _ ⟨Set.Ici z, measurableSet_Ici, rfl⟩
    (atl_A_meas T z k (q * m)), atl_box_low T k (q * m) z,
    ← Measure.map_apply (atl_D_meas T _) measurableSet_Ici, T.law, mul_comm]

lemma atl_run_disj {μ : Measure ℝ} (T : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (z : ℝ) :
    Pairwise (Function.onFun Disjoint (atl_run T m k z)) := by
  intro q q' hqq'
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  rcases lt_or_gt_of_ne hqq' with h | h
  · have := Nat.mul_le_mul_right m (show q + 1 ≤ q' by omega)
    rw [add_mul, one_mul] at this
    exact h1.2 (h2.1 (q * m) (by omega))
  · have := Nat.mul_le_mul_right m (show q' + 1 ≤ q by omega)
    rw [add_mul, one_mul] at this
    exact h2.2 (h1.1 (q' * m) (by omega))

/-- The credited surplus `w (min(Y_i, z) - Z_i)⁺` in `ℝ≥0∞`. -/
noncomputable def atl_H {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m i : ℕ) (w z : ℝ)
    (ω : T.Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (w * max 0 (min (atl_Y T π m i ω) z - ∑ j ∈ Finset.range m, T.D (i + j) ω))

lemma atl_H_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m i : ℕ) (w z : ℝ) :
    Measurable[T.𝓕 (i + m)] (atl_H T π m i w z) := by
  have hY : Measurable[T.𝓕 (i + m)] (atl_Y T π m i) :=
    (atl_Y_meas T π m i).mono (T.𝓕.mono (by omega)) le_rfl
  have hZ : Measurable[T.𝓕 (i + m)] (fun ω => ∑ j ∈ Finset.range m, T.D (i + j) ω) :=
    Finset.measurable_sum _ (fun j hj => (T.meas (i + j)).mono
      (T.𝓕.mono (by have := Finset.mem_range.1 hj; omega)) le_rfl)
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.max
    ((hY.min measurable_const).sub hZ)))

/-- Freezing the window demands: `E H_i = E w ψ(min(Y_i, z))`. -/
lemma atl_freeze_H (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) (m : ℕ)
    (w : ℝ) (hw : 0 ≤ w) (z : ℝ) (S T : DemandEnv μ) (π : Policy T) (i : ℕ) :
    ∫⁻ ω, atl_H T π m i w z ω ∂T.P = ∫⁻ ω, ENNReal.ofReal (w * ∫ ω', max 0
      (min (atl_Y T π m i ω) z - ∑ j ∈ Finset.range m, S.D j ω') ∂S.P) ∂T.P := by
  have hV : Measurable[atl_G T i m] (fun ω (j : Fin m) => T.D (i + j) ω) := by
    let _ := atl_G T i m
    exact measurable_pi_lambda _ (fun j => atl_G_meas T i m j j.isLt)
  have hVm : Measurable (fun ω (j : Fin m) => T.D (i + j) ω) := hV.mono (atl_G_le T i m) le_rfl
  have hYb : Measurable[T.𝓕 i] (fun ω => min (atl_Y T π m i ω) z) :=
    (atl_Y_meas T π m i).min measurable_const
  have hYbm : Measurable (fun ω => min (atl_Y T π m i ω) z) := hYb.mono (T.𝓕.le i) le_rfl
  have hind : IndepFun (fun ω => min (atl_Y T π m i ω) z) (fun ω (j : Fin m) => T.D (i + j) ω)
      T.P := by
    have h1 : Indep (MeasurableSpace.comap (fun ω (j : Fin m) => T.D (i + j) ω) inferInstance)
        (MeasurableSpace.comap (fun ω => min (atl_Y T π m i ω) z) inferInstance) T.P :=
      indep_of_indep_of_le_left (indep_of_indep_of_le_right (atl_G_indep T i m) hYb.comap_le)
        hV.comap_le
    exact ((IndepFun_iff_Indep _ _ _).2 h1).symm
  have hF : Measurable (fun x : ℝ × (Fin m → ℝ) =>
      ENNReal.ofReal (w * max 0 (x.1 - ∑ j : Fin m, x.2 j))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.max
      (measurable_fst.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_snd)))))
  have hfr := atl_freeze hYbm hVm hind _ hF
  rw [atl_law_block T i m] at hfr
  have hZS : Measurable (fun ω' => ∑ j ∈ Finset.range m, S.D j ω') :=
    Finset.measurable_sum _ (fun j _ => atl_D_meas S j)
  have hZS0 : ∀ᵐ ω' ∂S.P, 0 ≤ ∑ j ∈ Finset.range m, S.D j ω' := by
    filter_upwards [atl_demand_nonneg hμ S] with ω' hω'
    exact Finset.sum_nonneg (fun j _ => hω' j)
  have hV0 : Measurable (fun ω' (j : Fin m) => S.D (0 + j) ω') :=
    measurable_pi_lambda _ (fun j => atl_D_meas S _)
  have hinner : ∀ x : ℝ, ∫⁻ v, ENNReal.ofReal (w * max 0 (x - ∑ j : Fin m, v j))
      ∂(Measure.pi fun _ : Fin m => μ)
      = ENNReal.ofReal (w * ∫ ω', max 0 (x - ∑ j ∈ Finset.range m, S.D j ω') ∂S.P) := by
    intro x
    have hFx : Measurable (fun v : Fin m → ℝ => ENNReal.ofReal (w * max 0 (x - ∑ j : Fin m, v j))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.max
        (measurable_const.sub (Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)))))
    have hint' : Integrable (fun ω' => w * max 0 (x - ∑ j ∈ Finset.range m, S.D j ω')) S.P :=
      (atl_int_pos S.P _ hZS hZS0 x).const_mul w
    have hnn : 0 ≤ᵐ[S.P] (fun ω' => w * max 0 (x - ∑ j ∈ Finset.range m, S.D j ω')) :=
      Eventually.of_forall (fun ω' => mul_nonneg hw (le_max_left _ _))
    rw [← atl_law_block S 0 m, lintegral_map hFx hV0, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal hint' hnn]
    congr 1
    funext ω'
    simp only [zero_add]
    rw [Fin.sum_univ_eq_sum_range (fun j => S.D j ω') m]
  have hL : ∀ ω, atl_H T π m i w z ω
      = ENNReal.ofReal (w * max 0 (min (atl_Y T π m i ω) z - ∑ j : Fin m, T.D (i + j) ω)) := by
    intro ω
    unfold atl_H
    rw [Fin.sum_univ_eq_sum_range (fun j => T.D (i + j) ω) m]
  simp only at hfr
  simp_rw [hL]
  rw [hfr]
  simp_rw [hinner]

lemma atl_termD (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (m : ℕ) (hm : 1 ≤ m) (S T : DemandEnv μ)
    (π : Policy T) (i : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
        ∫ ω', max 0 (min (atl_Y T π m i ω) (nvTarget μ h p)
          - ∑ j ∈ Finset.range m, S.D j ω') ∂S.P) ∂T.P
      ≤ ∫⁻ ω, ENNReal.ofReal (atl_selTerm m w (nvTarget μ h p) (fun k => T.D k ω)
          (fun k => π.y k ω) i) ∂T.P := by
  have hρ1 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hρ0 : 0 ≤ p / (p + h) := div_nonneg hp.le (by linarith)
  have hlam0 : 0 ≤ (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) :=
    div_nonneg (by linarith) (by have := pow_lt_one₀ hρ0 hρ1 (by omega : m ≠ 0); linarith)
  set z := nvTarget μ h p with hz
  set lam := (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) with hlam
  -- the selected term as an indicator
  have h1 : ∀ ω, ENNReal.ofReal (atl_selTerm m w z (fun k => T.D k ω) (fun k => π.y k ω) i)
      = (⋃ q, atl_run T m (i + m) z q).indicator
          ((atl_low T m i z).indicator (atl_H T π m i w z)) ω := by
    intro ω
    have hmem : ω ∈ (⋃ q, atl_run T m (i + m) z q) ∩ atl_low T m i z
        ↔ atl_sel m (fun k => T.D k ω) z i := by
      simp only [Set.mem_inter_iff, Set.mem_iUnion, atl_run, atl_low, Set.mem_ofPred_eq, atl_sel]
      exact and_comm
    rw [Set.indicator_indicator]
    unfold atl_selTerm
    split_ifs with hs
    · exact (Set.indicator_of_mem (hmem.2 hs) (atl_H T π m i w z)).symm
    · rw [Set.indicator_of_notMem (fun h' => hs (hmem.1 h')), ENNReal.ofReal_zero]
  have hEm : ∀ q, MeasurableSet (atl_run T m (i + m) z q) :=
    fun q => atl_G_le T (i + m) (q * m + 1) _ (atl_run_meas T m (i + m) z q)
  have hg : Measurable[T.𝓕 (i + m)] ((atl_low T m i z).indicator (atl_H T π m i w z)) :=
    (atl_H_meas T π m i w z).indicator (atl_A_meas T z i m)
  -- factorization over the independent run events
  have h3 : ∫⁻ ω, (⋃ q, atl_run T m (i + m) z q).indicator
        ((atl_low T m i z).indicator (atl_H T π m i w z)) ω ∂T.P
      = (∑' q, T.P (atl_run T m (i + m) z q))
        * ∫⁻ ω, (atl_low T m i z).indicator (atl_H T π m i w z) ω ∂T.P := by
    rw [lintegral_indicator (MeasurableSet.iUnion hEm),
      lintegral_iUnion hEm (atl_run_disj T m hm (i + m) z), ← ENNReal.tsum_mul_right]
    congr 1
    funext q
    rw [← lintegral_indicator (hEm q)]
    have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (atl_G_le T (i + m) (q * m + 1)) (T.𝓕.le (i + m)) (atl_G_indep T (i + m) (q * m + 1))
      ((measurable_const : Measurable[atl_G T (i + m) (q * m + 1)] (fun _ : T.Ω => (1 : ℝ≥0∞))).indicator
        (atl_run_meas T m (i + m) z q)) hg
    rw [lintegral_indicator_const (hEm q), one_mul] at hprod
    rw [← hprod]
    congr 1
    funext ω
    by_cases hω : ω ∈ atl_run T m (i + m) z q
    · simp [hω]
    · simp [hω]
  -- the selection weight is at least `λ`
  have h5 : ENNReal.ofReal lam ≤ ∑' q, T.P (atl_run T m (i + m) z q) := by
    simp_rw [atl_run_prob T m (i + m) z]
    have hb : μ (Set.Ici z) = 1 - μ (Set.Iio z) := by
      rw [← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio]
    exact atl_geom _ _ m hm (p / (p + h)) hρ1 (atl_Iio_le μ hμ h p hh hp) (measure_ne_top _ _) hb
  -- almost surely the indicator of an all-low window can be dropped
  have h6 : ∫⁻ ω, (atl_low T m i z).indicator (atl_H T π m i w z) ω ∂T.P
      = ∫⁻ ω, atl_H T π m i w z ω ∂T.P := by
    apply lintegral_congr_ae
    filter_upwards [atl_demand_nonneg hμ T] with ω hω
    by_cases hLw : ω ∈ atl_low T m i z
    · exact Set.indicator_of_mem hLw _
    · rw [Set.indicator_of_notMem hLw]
      have hex : ∃ j < m, z ≤ T.D (i + j) ω := by
        by_contra hc
        apply hLw
        show ∀ j < m, T.D (i + j) ω < z
        intro j hj
        by_contra hc2
        exact hc ⟨j, hj, not_lt.1 hc2⟩
      obtain ⟨j, hj, hzj⟩ := hex
      have hZ : T.D (i + j) ω ≤ ∑ j' ∈ Finset.range m, T.D (i + j') ω :=
        Finset.single_le_sum (f := fun j' => T.D (i + j') ω) (fun j' _ => hω _)
          (Finset.mem_range.2 hj)
      have h0 : max 0 (min (atl_Y T π m i ω) z - ∑ j' ∈ Finset.range m, T.D (i + j') ω) = 0 :=
        max_eq_left (by linarith [min_le_right (atl_Y T π m i ω) z])
      unfold atl_H
      rw [h0, mul_zero, ENNReal.ofReal_zero]
  have h7 := atl_freeze_H μ hμ m w hw z S T π i
  calc ∫⁻ ω, ENNReal.ofReal (lam * w * ∫ ω', max 0 (min (atl_Y T π m i ω) z
          - ∑ j ∈ Finset.range m, S.D j ω') ∂S.P) ∂T.P
      = ENNReal.ofReal lam * ∫⁻ ω, ENNReal.ofReal (w * ∫ ω', max 0 (min (atl_Y T π m i ω) z
          - ∑ j ∈ Finset.range m, S.D j ω') ∂S.P) ∂T.P := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        funext ω
        rw [← ENNReal.ofReal_mul hlam0, mul_assoc]
    _ ≤ (∑' q, T.P (atl_run T m (i + m) z q)) * ∫⁻ ω, ENNReal.ofReal (w * ∫ ω', max 0
          (min (atl_Y T π m i ω) z - ∑ j ∈ Finset.range m, S.D j ω') ∂S.P) ∂T.P := by
        gcongr
    _ = ∫⁻ ω, ENNReal.ofReal (atl_selTerm m w z (fun k => T.D k ω) (fun k => π.y k ω) i)
          ∂T.P := by
        rw [← h7, ← h6, ← h3]
        congr 1
        funext ω
        exact (h1 ω).symm

/-! ## Assembly -/

lemma atl_sum_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ≥0∞) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∫⁻ ω, f i ω ∂P ≤ ∫⁻ ω, ∑ i ∈ Finset.range n, f i ω ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (add_le_add ih le_rfl).trans (le_lintegral_add _ _)

/-- One window: `φ(s_adj) ≤ E[g-part + selected surplus]`. -/
lemma atl_term (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (sAdj : ℝ)
    (hsAdj : sAdj = sInf {s : ℝ | 0 ≤ s ∧ p ≤ (p + h) * (μ (Set.Iic s)).toReal +
      (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
        (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal})
    (T : DemandEnv μ) (π : Policy T) (i : ℕ) :
    ENNReal.ofReal (mismatch μ h p sAdj + (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
        ∫ ω, max 0 (sAdj - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P)
      ≤ ∫⁻ ω, (ENNReal.ofReal (h * max 0 (atl_Y T π m i ω - T.D i ω)
          + p * max 0 (T.D i ω - atl_Y T π m i ω))
        + ENNReal.ofReal (atl_selTerm m w (nvTarget μ h p) (fun k => T.D k ω)
            (fun k => π.y k ω) i)) ∂T.P := by
  have hρ1 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hρ0 : 0 ≤ p / (p + h) := div_nonneg hp.le (by linarith)
  have hlam0 : 0 ≤ (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) :=
    div_nonneg (by linarith) (by have := pow_lt_one₀ hρ0 hρ1 (by omega : m ≠ 0); linarith)
  have hz0 : 0 ≤ nvTarget μ h p := Real.sInf_nonneg (fun a ha => ha.1)
  have hZS : Measurable (fun ω' => ∑ j ∈ Finset.range m, S.D j ω') :=
    Finset.measurable_sum _ (fun j _ => atl_D_meas S j)
  have hZS0 : ∀ᵐ ω' ∂S.P, 0 ≤ ∑ j ∈ Finset.range m, S.D j ω' := by
    filter_upwards [atl_demand_nonneg hμ S] with ω' hω'
    exact Finset.sum_nonneg (fun j _ => hω' j)
  have hC := atl_termC μ hint h p hh hp m T π i
  have hD := atl_termD μ hμ h p w hh hp hw m hm S T π i
  have hmeas : Measurable (fun ω =>
      ENNReal.ofReal (mismatch μ h p (min (atl_Y T π m i ω) (nvTarget μ h p)))) :=
    ENNReal.measurable_ofReal.comp ((atl_mis_cont μ hint h p hh.le hp.le).measurable.comp
      (((atl_Y_meas T π m i).mono (T.𝓕.le i) le_rfl).min measurable_const))
  calc ENNReal.ofReal (mismatch μ h p sAdj + (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
        ∫ ω, max 0 (sAdj - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P)
      = ∫⁻ _ω, ENNReal.ofReal (mismatch μ h p sAdj + (1 - p / (p + h)) /
          (1 - (p / (p + h)) ^ m) * w *
          ∫ ω, max 0 (sAdj - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P) ∂T.P := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (mismatch μ h p (min (atl_Y T π m i ω) (nvTarget μ h p)))
        + ENNReal.ofReal ((1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
          ∫ ω', max 0 (min (atl_Y T π m i ω) (nvTarget μ h p)
            - ∑ j ∈ Finset.range m, S.D j ω') ∂S.P)) ∂T.P := by
        apply lintegral_mono
        intro ω
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        have hy0 : 0 ≤ min (atl_Y T π m i ω) (nvTarget μ h p) :=
          le_min (atl_stock_nonneg m _ _ i) hz0
        exact atl_phi_min μ hint h p hh hp S.P (fun ω' => ∑ j ∈ Finset.range m, S.D j ω') hZS
          hZS0 _ (mul_nonneg hlam0 hw) sAdj hsAdj _ hy0
    _ = ∫⁻ ω, ENNReal.ofReal (mismatch μ h p (min (atl_Y T π m i ω) (nvTarget μ h p))) ∂T.P
        + ∫⁻ ω, ENNReal.ofReal ((1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
          ∫ ω', max 0 (min (atl_Y T π m i ω) (nvTarget μ h p)
            - ∑ j ∈ Finset.range m, S.D j ω') ∂S.P) ∂T.P :=
        lintegral_add_left hmeas _
    _ ≤ _ := (add_le_add hC hD).trans (le_lintegral_add _ _)

/-- `n φ(s_adj) ≤ E ∑_{t < n + m - 1} c_t` for every environment and policy. -/
lemma atl_main (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (sAdj : ℝ)
    (hsAdj : sAdj = sInf {s : ℝ | 0 ≤ s ∧ p ≤ (p + h) * (μ (Set.Iic s)).toReal +
      (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
        (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal})
    (T : DemandEnv μ) (π : Policy T) (n : ℕ) :
    (n : ℝ≥0∞) * ENNReal.ofReal (mismatch μ h p sAdj + (1 - p / (p + h)) /
        (1 - (p / (p + h)) ^ m) * w * ∫ ω, max 0 (sAdj - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P)
      ≤ ∫⁻ ω, ∑ t ∈ Finset.range (n + m - 1), ENNReal.ofReal
          (periodCost m h p w (fun k => T.D k ω) (fun k => π.y k ω) t) ∂T.P := by
  calc (n : ℝ≥0∞) * ENNReal.ofReal (mismatch μ h p sAdj + (1 - p / (p + h)) /
        (1 - (p / (p + h)) ^ m) * w * ∫ ω, max 0 (sAdj - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P)
      = ∑ _i ∈ Finset.range n, ENNReal.ofReal (mismatch μ h p sAdj + (1 - p / (p + h)) /
        (1 - (p / (p + h)) ^ m) * w * ∫ ω, max 0 (sAdj - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range n, ∫⁻ ω, (ENNReal.ofReal (h * max 0 (atl_Y T π m i ω - T.D i ω)
          + p * max 0 (T.D i ω - atl_Y T π m i ω))
        + ENNReal.ofReal (atl_selTerm m w (nvTarget μ h p) (fun k => T.D k ω)
            (fun k => π.y k ω) i)) ∂T.P :=
        Finset.sum_le_sum (fun i _ => atl_term μ hμ hint m hm h p w hh hp hw S sAdj hsAdj T π i)
    _ ≤ ∫⁻ ω, ∑ i ∈ Finset.range n, (ENNReal.ofReal (h * max 0 (atl_Y T π m i ω - T.D i ω)
          + p * max 0 (T.D i ω - atl_Y T π m i ω))
        + ENNReal.ofReal (atl_selTerm m w (nvTarget μ h p) (fun k => T.D k ω)
            (fun k => π.y k ω) i)) ∂T.P :=
        atl_sum_lintegral_le T.P _ n
    _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [atl_demand_nonneg hμ T] with ω hω
        exact atl_path_cost m hm h p w (nvTarget μ h p) hh.le hp.le hw (fun k => T.D k ω)
          (fun k => π.y k ω) hω n

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (S : DemandEnv μ) (sAdj : ℝ)
    (hsAdj : sAdj = sInf {s : ℝ | 0 ≤ s ∧ p ≤ (p + h) * (μ (Set.Iic s)).toReal +
      (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
        (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal}) :
    ENNReal.ofReal (mismatch μ h p sAdj + (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
        ∫ ω, max 0 (sAdj - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P)
      ≤ optCost μ m h p w := by
  unfold optCost
  refine le_iInf (fun T => le_iInf (fun π => ?_))
  unfold avgCost
  exact atl_limsup _ _ m hm
    (fun n => atl_main μ hμ hint m hm h p w hh hp hw S sAdj hsAdj T π n)
