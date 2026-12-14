-- Prove2me | solution 1 for PerishableInventory.clearing_cycle_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:49.913064+00:00
-- url     : https://prove2.me/submissions/cf8fbdcc-05e6-46d3-b57f-d9937075b7d6

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! # Shared base for Lemma 1 (Clearing Cycles)

Pathwise facts about the FIFO dynamics (nonnegativity, stock bounds, the reset at a clearing
demand, the restart after it, dependence on a prefix), measurability of the dynamics as functions
of the demand and target sequences, and the canonical form of a cycle policy used by the
stationary construction. All names carry the prefix `l1_`. -/

/-! ## Nonnegativity and the stock after ordering -/

lemma l1_preInv_nonneg (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, 0 ≤ preInv m d y t k := by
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

lemma l1_postOrder_nonneg (m : ℕ) (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k) (r : ℝ) (k : ℕ) :
    0 ≤ postOrder m x r k := by
  unfold postOrder
  split_ifs
  · exact add_nonneg (hx k) (le_max_left _ _)
  · exact hx k

lemma l1_postInv_nonneg (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) : 0 ≤ postInv m d y t k :=
  l1_postOrder_nonneg m _ (l1_preInv_nonneg m d y t) _ k

lemma l1_expiry_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ expiry m d y t := by
  unfold expiry leftover
  exact le_min (l1_postInv_nonneg m d y t 0) (le_max_left _ _)

lemma l1_stock_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ stockAfterOrder m d y t :=
  Finset.sum_nonneg (fun k _ => l1_postInv_nonneg m d y t k)

lemma l1_sum_postOrder (m : ℕ) (hm : 1 ≤ m) (x : ℕ → ℝ) (r : ℝ) :
    ∑ k ∈ Finset.range m, postOrder m x r k = max (∑ k ∈ Finset.range m, x k) r := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : ∀ k ∈ Finset.range m', postOrder (m' + 1) x r k = x k := by
    intro k hk
    have := Finset.mem_range.1 hk
    unfold postOrder
    rw [if_neg (by omega)]
  have h2 : postOrder (m' + 1) x r m' = x m' + max 0 (r - ∑ j ∈ Finset.range (m' + 1), x j) := by
    unfold postOrder
    rw [if_pos (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_congr rfl h1, h2]
  set T := ∑ j ∈ Finset.range (m' + 1), x j with hT
  have hT' : T = ∑ k ∈ Finset.range m', x k + x m' := Finset.sum_range_succ _ _
  rcases le_total r T with h | h
  · rw [max_eq_left (by linarith : r - T ≤ 0), max_eq_left h]
    linarith
  · rw [max_eq_right (by linarith : 0 ≤ r - T), max_eq_right h]
    linarith

lemma l1_sum_age (m : ℕ) (hm : 1 ≤ m) (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k) (d : ℝ) :
    ∑ k ∈ Finset.range m, ageStock m v d k ≤ ∑ k ∈ Finset.range m, v k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : ageStock (m' + 1) v d m' = 0 := by
    unfold ageStock; rw [if_neg (by omega)]
  have hle : ∀ k ∈ Finset.range m', ageStock (m' + 1) v d k ≤ v (k + 1) := by
    intro k hk
    have := Finset.mem_range.1 hk
    unfold ageStock
    rw [if_pos (by omega)]
    exact min_le_left _ _
  rw [hlast, add_zero]
  have := Finset.sum_le_sum hle
  linarith [hv 0]

/-- Stock after ordering is `max I_t y_t`. -/
lemma l1_stock_eq (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    stockAfterOrder m d y t = max (∑ k ∈ Finset.range m, preInv m d y t k) (y t) :=
  l1_sum_postOrder m hm _ _

/-- The on-hand inventory at the start of a period is at most the previous stock after ordering. -/
lemma l1_onhand_succ_le (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range m, preInv m d y (t + 1) k ≤ stockAfterOrder m d y t := by
  simp only [preInv]
  exact l1_sum_age m hm _ (fun k => l1_postInv_nonneg m d y t k) (d t)

/-- With targets at most `z`, the on-hand inventory stays at most `max 0 z`. -/
lemma l1_onhand_le (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (z : ℝ) (hy : ∀ t, y t ≤ z) (t : ℕ) :
    ∑ k ∈ Finset.range m, preInv m d y t k ≤ max 0 z := by
  induction t with
  | zero => simp [preInv]
  | succ t ih =>
    refine (l1_onhand_succ_le m hm d y t).trans ?_
    rw [l1_stock_eq m hm]
    exact max_le ih ((hy t).trans (le_max_right _ _))

/-- Under targets at most `z ≥ 0`, the stock after ordering lies in `[y_t, z]`. -/
lemma l1_stock_bounds (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (hy : ∀ t, y t ≤ z) (t : ℕ) :
    y t ≤ stockAfterOrder m d y t ∧ stockAfterOrder m d y t ≤ z := by
  rw [l1_stock_eq m hm]
  have := l1_onhand_le m hm d y z hy t
  rw [max_eq_right hz] at this
  exact ⟨le_max_right _ _, max_le this (hy t)⟩

/-- A target is never above the stock after ordering. -/
lemma l1_target_le_stock (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    y t ≤ stockAfterOrder m d y t := by
  rw [l1_stock_eq m hm]; exact le_max_right _ _

/-! ## The reset at a clearing demand and the restart after it -/

/-- If demand covers the whole stock after ordering, the next period starts empty. -/
lemma l1_reset (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) (hc : stockAfterOrder m d y t ≤ d t) :
    preInv m d y (t + 1) = fun _ => 0 := by
  funext k
  simp only [preInv, ageStock]
  split_ifs with hk
  · unfold leftover
    have hsum : ∑ j ∈ Finset.range (k + 1 + 1), postOrder m (preInv m d y t) (y t) j ≤ d t := by
      refine le_trans ?_ hc
      unfold stockAfterOrder postInv
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun j _ _ => l1_postInv_nonneg m d y t j)
    rw [max_eq_left (by linarith)]
    exact le_antisymm (min_le_right _ _)
      (le_min (l1_postInv_nonneg m d y t (k + 1)) le_rfl)
  · rfl

/-- A store that is empty at the start of period `j` runs from then on like a store that starts
empty at date `0` and faces the shifted demands and targets. -/
lemma l1_preInv_shift (m : ℕ) (d y : ℕ → ℝ) (j : ℕ) (h0 : preInv m d y j = fun _ => 0) :
    ∀ k, preInv m d y (j + k) = preInv m (fun i => d (j + i)) (fun i => y (j + i)) k := by
  intro k
  induction k with
  | zero => simpa [preInv] using h0
  | succ k ih =>
    rw [show j + (k + 1) = (j + k) + 1 by omega]
    simp only [preInv]
    rw [ih]

lemma l1_postInv_shift (m : ℕ) (d y : ℕ → ℝ) (j : ℕ) (h0 : preInv m d y j = fun _ => 0)
    (k : ℕ) :
    postInv m d y (j + k) = postInv m (fun i => d (j + i)) (fun i => y (j + i)) k := by
  simp only [postInv]
  rw [l1_preInv_shift m d y j h0 k]

lemma l1_stock_shift (m : ℕ) (d y : ℕ → ℝ) (j : ℕ) (h0 : preInv m d y j = fun _ => 0)
    (k : ℕ) :
    stockAfterOrder m d y (j + k) =
      stockAfterOrder m (fun i => d (j + i)) (fun i => y (j + i)) k := by
  unfold stockAfterOrder
  rw [l1_postInv_shift m d y j h0 k]

lemma l1_expiry_shift (m : ℕ) (d y : ℕ → ℝ) (j : ℕ) (h0 : preInv m d y j = fun _ => 0)
    (k : ℕ) :
    expiry m d y (j + k) = expiry m (fun i => d (j + i)) (fun i => y (j + i)) k := by
  unfold expiry
  rw [l1_postInv_shift m d y j h0 k]

lemma l1_periodCost_shift (m : ℕ) (h p w : ℝ) (d y : ℕ → ℝ) (j : ℕ)
    (h0 : preInv m d y j = fun _ => 0) (k : ℕ) :
    periodCost m h p w d y (j + k) =
      periodCost m h p w (fun i => d (j + i)) (fun i => y (j + i)) k := by
  unfold periodCost
  rw [l1_stock_shift m d y j h0 k, l1_expiry_shift m d y j h0 k]

/-! ## Dependence on a prefix -/

lemma l1_preInv_congr (m : ℕ) (d d' y y' : ℕ → ℝ) (t : ℕ) (hd : ∀ i < t, d i = d' i)
    (hy : ∀ i < t, y i = y' i) : preInv m d y t = preInv m d' y' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [preInv]
    rw [ih (fun i hi => hd i (by omega)) (fun i hi => hy i (by omega)),
      hd t (by omega), hy t (by omega)]

lemma l1_periodCost_congr (m : ℕ) (h p w : ℝ) (d d' y y' : ℕ → ℝ) (t : ℕ)
    (hd : ∀ i ≤ t, d i = d' i) (hy : ∀ i ≤ t, y i = y' i) :
    periodCost m h p w d y t = periodCost m h p w d' y' t := by
  have hp : preInv m d y t = preInv m d' y' t :=
    l1_preInv_congr m d d' y y' t (fun i hi => hd i hi.le) (fun i hi => hy i hi.le)
  have hq : postInv m d y t = postInv m d' y' t := by
    simp only [postInv]; rw [hp, hy t le_rfl]
  unfold periodCost stockAfterOrder expiry
  rw [hq, hd t le_rfl]

/-! ## Measurability of the dynamics in the demand and target sequences -/

lemma l1_postOrder_meas (m k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2 k) := by
  unfold postOrder
  by_cases hk : k = m - 1
  · simp only [if_pos hk]
    exact ((measurable_pi_apply k).comp measurable_fst).add (measurable_const.max
      (measurable_snd.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_fst))))
  · simp only [if_neg hk]
    exact (measurable_pi_apply k).comp measurable_fst

lemma l1_postOrder_fun_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2) :=
  measurable_pi_lambda _ (fun j => l1_postOrder_meas m j)

lemma l1_leftover_meas (k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => leftover z.1 z.2 k) := by
  unfold leftover
  exact ((measurable_pi_apply k).comp measurable_fst).min (measurable_const.max
    ((Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_fst)).sub
      measurable_snd))

lemma l1_age_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => ageStock m (postOrder m z.1 z.2.1) z.2.2) := by
  have hpo : Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => postOrder m z.1 z.2.1) :=
    measurable_pi_lambda _ (fun j => (l1_postOrder_meas m j).comp
      (measurable_fst.prodMk measurable_snd.fst))
  refine measurable_pi_lambda _ (fun k => ?_)
  simp only [ageStock]
  split_ifs
  · exact (l1_leftover_meas (k + 1)).comp (hpo.prodMk measurable_snd.snd)
  · exact measurable_const

/-- `preInv` is jointly measurable in the demand and target sequences. -/
lemma l1_preInv_seq_meas (m t : ℕ) :
    Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => preInv m q.1 q.2 t) := by
  induction t with
  | zero => simp only [preInv]; exact measurable_const
  | succ t ih =>
    simp only [preInv]
    exact (l1_age_meas m).comp (ih.prodMk (((measurable_pi_apply t).comp measurable_snd).prodMk
      ((measurable_pi_apply t).comp measurable_fst)))

lemma l1_postInv_seq_meas (m t : ℕ) :
    Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => postInv m q.1 q.2 t) :=
  (l1_postOrder_fun_meas m).comp ((l1_preInv_seq_meas m t).prodMk
    ((measurable_pi_apply t).comp measurable_snd))

lemma l1_stock_seq_meas (m t : ℕ) :
    Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => stockAfterOrder m q.1 q.2 t) :=
  Finset.measurable_sum _ (fun k _ => (measurable_pi_apply k).comp (l1_postInv_seq_meas m t))

lemma l1_expiry_seq_meas (m t : ℕ) :
    Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => expiry m q.1 q.2 t) :=
  (l1_leftover_meas 0).comp ((l1_postInv_seq_meas m t).prodMk
    ((measurable_pi_apply t).comp measurable_fst))

/-- The cost of period `t` is jointly measurable in the demand and target sequences. -/
lemma l1_periodCost_seq_meas (m : ℕ) (h p w : ℝ) (t : ℕ) :
    Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => periodCost m h p w q.1 q.2 t) := by
  unfold periodCost
  have hY := l1_stock_seq_meas m t
  have hD : Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => q.1 t) :=
    (measurable_pi_apply t).comp measurable_fst
  exact ((measurable_const.mul (measurable_const.max (hY.sub hD))).add
    (measurable_const.mul (measurable_const.max (hD.sub hY)))).add
    (measurable_const.mul (l1_expiry_seq_meas m t))

/-- Measurability of the dynamics of a policy with respect to the information of its period. -/
lemma l1_preInv_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m : ℕ) (t : ℕ) :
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
    exact (l1_age_meas m).comp (h1.prodMk (h2.prodMk (T.meas t)))

lemma l1_stock_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m t : ℕ) :
    Measurable[T.𝓕 t] (fun ω => stockAfterOrder m (fun k => T.D k ω) (fun k => π.y k ω) t) := by
  show Measurable[T.𝓕 t] (fun ω => ∑ k ∈ Finset.range m,
    postOrder m (preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) (π.y t ω) k)
  exact (Finset.measurable_sum _ (fun k _ => l1_postOrder_meas m k)).comp
    ((l1_preInv_meas T π m t).prodMk (π.adapted t))

lemma l1_D_meas {μ : Measure ℝ} (T : DemandEnv μ) (t : ℕ) : Measurable (T.D t) :=
  (T.meas t).mono (T.𝓕.le (t + 1)) le_rfl

lemma l1_periodCost_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m : ℕ) (h p w : ℝ)
    (t : ℕ) :
    Measurable (fun ω => periodCost m h p w (fun k => T.D k ω) (fun k => π.y k ω) t) := by
  have hD : Measurable (fun ω => (fun k => T.D k ω)) :=
    measurable_pi_lambda _ (fun k => l1_D_meas T k)
  have hy : Measurable (fun ω => (fun k => π.y k ω)) :=
    measurable_pi_lambda _ (fun k => (π.adapted k).mono (T.𝓕.le k) le_rfl)
  have hc := (l1_periodCost_seq_meas m h p w t).comp (hD.prodMk hy)
  exact hc

/-! ## Clearing lengths -/

theorem l1_CL_shift (ξ : ℕ → ℝ) (z : ℝ) (k : ℕ) :
    clearingLength (fun i => ξ (k + i)) z 0 = clearingLength ξ z k := by
  unfold clearingLength
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [show k + (0 + N - 1) = k + N - 1 by omega] at h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [show k + (0 + N - 1) = k + N - 1 by omega]⟩

/-- `t < N` exactly when some draw clears and none of the first `t` draws does. -/
theorem l1_lt_CL_iff (ξ : ℕ → ℝ) (z : ℝ) (t : ℕ) :
    t < clearingLength ξ z 0 ↔ (∃ j, z ≤ ξ j) ∧ ∀ i < t, ξ i < z := by
  unfold clearingLength
  constructor
  · intro ht
    have hne : {N : ℕ | 1 ≤ N ∧ z ≤ ξ (0 + N - 1)}.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Nat.sInf_empty] at ht
      omega
    obtain ⟨N, hN⟩ := hne
    refine ⟨⟨N - 1, by simpa using hN.2⟩, fun i hi => ?_⟩
    by_contra hc
    push Not at hc
    have hmem : i + 1 ∈ {N : ℕ | 1 ≤ N ∧ z ≤ ξ (0 + N - 1)} := ⟨by omega, by simpa using hc⟩
    have := Nat.sInf_le hmem
    omega
  · rintro ⟨⟨j, hj⟩, hlt⟩
    set S := {N : ℕ | 1 ≤ N ∧ z ≤ ξ (0 + N - 1)} with hS
    have hne : S.Nonempty := ⟨j + 1, by omega, by simpa using hj⟩
    obtain ⟨h1, h2⟩ : sInf S ∈ S := Nat.sInf_mem hne
    by_contra hc
    push Not at hc
    have h3 := hlt (sInf S - 1) (by omega)
    have e : 0 + sInf S - 1 = sInf S - 1 := by omega
    rw [e] at h2
    linarith

/-! ## Canonical form of a cycle policy

A canonical policy is a family `f k : (history) → [0, 1] → ℝ`. On the canonical sample space
`ℕ → ℝ × [0, 1]`, date `k` carries a demand `(ω k).1` and a uniform draw `(ω k).2`; the target on
date `k` is `f k (history before k) (ω k).2`, where the history records (target, demand) on the
dates `i < k` and `(0, 0)` after. -/

/-- Canonical history before date `k`. -/
noncomputable def l1_hist (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (ω : ℕ → ℝ × unitInterval) : ℕ → ℕ → ℝ × ℝ
  | 0 => fun _ => (0, 0)
  | k + 1 => Function.update (l1_hist f ω k) k (f k (l1_hist f ω k) (ω k).2, (ω k).1)

/-- Canonical target on date `k`. -/
noncomputable def l1_target (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (ω : ℕ → ℝ × unitInterval) (k : ℕ) : ℝ :=
  f k (l1_hist f ω k) (ω k).2

/-- The canonical product law: independent dates, each with a demand of law `μ` and an
independent uniform draw. -/
noncomputable def l1_P (μ : Measure ℝ) : Measure (ℕ → ℝ × unitInterval) :=
  Measure.infinitePi (fun _ : ℕ => μ.prod (volume : Measure unitInterval))

/-- Expected cost through the first clearing demand (at least `z`) of the canonical policy `f`,
starting from an empty store. -/
noncomputable def l1_cyc (μ : Measure ℝ) (m : ℕ) (h p w z : ℝ)
    (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => (ω k).1) z 0),
    ENNReal.ofReal (periodCost m h p w (fun k => (ω k).1) (l1_target f ω) t) ∂(l1_P μ)

instance l1_P_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (l1_P μ) := by
  unfold l1_P; infer_instance

lemma l1_hist_lt (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (ω : ℕ → ℝ × unitInterval) :
    ∀ k i, i < k → l1_hist f ω k i = (l1_target f ω i, (ω i).1) := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [l1_hist]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · rw [Function.update_of_ne (by omega), ih i h]
    · subst h; rw [Function.update_self]; rfl

lemma l1_hist_ge (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (ω : ℕ → ℝ × unitInterval) :
    ∀ k i, k ≤ i → l1_hist f ω k i = (0, 0) := by
  intro k
  induction k with
  | zero => intro i _; rfl
  | succ k ih =>
    intro i hi
    simp only [l1_hist]
    rw [Function.update_of_ne (by omega), ih i (by omega)]

/-! # Package LB, part a: pathwise cycle decomposition and conditional environments -/

/-! ## Pathwise decomposition into clearing cycles -/

/-- Cost of the clearing cycle that starts at `s`. -/
noncomputable def l1b_CC (d : ℕ → ℝ) (z : ℝ) (c : ℕ → ℝ≥0∞) (s : ℕ) : ℝ≥0∞ :=
  ∑ t ∈ Finset.range (clearingLength d z s), c (s + t)

/-- Cost of the periods after `a` reached with no clearing demand on the dates `a, a + 1, ...`
before them. -/
noncomputable def l1b_Tl (d : ℕ → ℝ) (z : ℝ) (c : ℕ → ℝ≥0∞) (a : ℕ) : ℝ≥0∞ :=
  ∑' i : ℕ, if (∀ k < i + 1, d (a + k) < z) then c (a + (i + 1)) else 0

lemma l1b_lt_CL (d : ℕ → ℝ) (z : ℝ) (s t : ℕ) (ht : t < clearingLength d z s) :
    ∀ k < t, d (s + k) < z := by
  rw [← l1_CL_shift d z s] at ht
  exact ((l1_lt_CL_iff _ z t).1 ht).2

lemma l1b_CC_le (d : ℕ → ℝ) (z : ℝ) (c : ℕ → ℝ≥0∞) (s : ℕ) :
    l1b_CC d z c s ≤ c s + l1b_Tl d z c s := by
  unfold l1b_CC l1b_Tl
  have key : ∀ N, N ≤ clearingLength d z s →
      ∑ t ∈ Finset.range N, c (s + t) ≤
        c s + ∑' i : ℕ, if (∀ k < i + 1, d (s + k) < z) then c (s + (i + 1)) else 0 := by
    intro N hN
    cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ', add_zero, add_comm]
      refine add_le_add le_rfl ?_
      calc ∑ i ∈ Finset.range N, c (s + (i + 1))
          = ∑ i ∈ Finset.range N,
              (if (∀ k < i + 1, d (s + k) < z) then c (s + (i + 1)) else 0) := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hi' := Finset.mem_range.1 hi
            rw [if_pos (l1b_lt_CL d z s (i + 1) (by omega))]
        _ ≤ _ := ENNReal.sum_le_tsum _
  exact key _ le_rfl

lemma l1b_Tl_le (d : ℕ → ℝ) (z : ℝ) (c : ℕ → ℝ≥0∞) (a : ℕ) :
    l1b_Tl d z c a ≤ c (a + 1) + l1b_Tl d z c (a + 1) := by
  unfold l1b_Tl
  rw [tsum_eq_zero_add' ENNReal.summable]
  refine add_le_add ?_ (ENNReal.tsum_le_tsum (fun i => ?_))
  · split_ifs
    · simp
    · exact zero_le
  · split_ifs with h1 h2
    · rw [show a + (i + 1 + 1) = a + 1 + (i + 1) by omega]
    · exfalso
      refine h2 (fun k hk => ?_)
      have := h1 (k + 1) (by omega)
      rwa [show a + (k + 1) = a + 1 + k by omega] at this
    · exact zero_le
    · exact le_rfl

lemma l1b_Tl_zero (d : ℕ → ℝ) (z : ℝ) (c : ℕ → ℝ≥0∞) (a : ℕ) (ha : z ≤ d a) :
    l1b_Tl d z c a = 0 := by
  unfold l1b_Tl
  refine ENNReal.tsum_eq_zero.2 (fun i => if_neg (fun hc => ?_))
  have := hc 0 (by omega)
  rw [add_zero] at this
  linarith

/-- Pathwise: the cycles that start by date `n` cost at most the first `n + 1` periods plus
the completion of the last cycle. -/
lemma l1b_path (d : ℕ → ℝ) (z : ℝ) (c : ℕ → ℝ≥0∞) (n : ℕ) :
    l1b_CC d z c 0 + ∑ j ∈ Finset.range n, (if z ≤ d j then l1b_CC d z c (j + 1) else 0) ≤
      ∑ t ∈ Finset.range (n + 1), c t + l1b_Tl d z c n := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add, Finset.sum_range_one]
    exact l1b_CC_le d z c 0
  | succ n ih =>
    have e1 : ∑ j ∈ Finset.range (n + 1), (if z ≤ d j then l1b_CC d z c (j + 1) else 0) =
        ∑ j ∈ Finset.range n, (if z ≤ d j then l1b_CC d z c (j + 1) else 0) +
          (if z ≤ d n then l1b_CC d z c (n + 1) else 0) := Finset.sum_range_succ _ _
    have e2 : ∑ t ∈ Finset.range (n + 1 + 1), c t =
        ∑ t ∈ Finset.range (n + 1), c t + c (n + 1) := Finset.sum_range_succ _ _
    rw [e1, e2]
    by_cases hn : z ≤ d n
    · rw [if_pos hn]
      rw [l1b_Tl_zero d z c n hn, add_zero] at ih
      have h2 := l1b_CC_le d z c (n + 1)
      calc l1b_CC d z c 0 + (∑ j ∈ Finset.range n,
              (if z ≤ d j then l1b_CC d z c (j + 1) else 0) + l1b_CC d z c (n + 1))
          = (l1b_CC d z c 0 + ∑ j ∈ Finset.range n,
              (if z ≤ d j then l1b_CC d z c (j + 1) else 0)) + l1b_CC d z c (n + 1) := by ring
        _ ≤ ∑ t ∈ Finset.range (n + 1), c t + (c (n + 1) + l1b_Tl d z c (n + 1)) :=
            add_le_add ih h2
        _ = _ := by ring
    · rw [if_neg hn, add_zero]
      have h2 := l1b_Tl_le d z c n
      calc _ ≤ ∑ t ∈ Finset.range (n + 1), c t + l1b_Tl d z c n := ih
        _ ≤ ∑ t ∈ Finset.range (n + 1), c t + (c (n + 1) + l1b_Tl d z c (n + 1)) :=
            add_le_add le_rfl h2
        _ = _ := by ring

/-! ## Conditioning on an event of the past -/

/-- Conditioning on an event `E` of a σ-algebra `G` keeps the law of any `M` independent of `G`
and its independence from `G`. -/
lemma l1b_cond_facts {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {M G : MeasurableSpace Ω} (hind : Indep M G P) (E : Set Ω)
    (hEG : MeasurableSet[G] E) (hE : MeasurableSet[mΩ] E) (hE0 : P E ≠ 0) :
    (∀ A, MeasurableSet[M] A → P[|E] A = P A) ∧ Indep M G (P[|E]) := by
  have hc : ∀ A, MeasurableSet[M] A → P[|E] A = P A := by
    intro A hA
    rw [cond_apply hE, Set.inter_comm E A, (Indep_iff _ _ _).1 hind A E hA hEG, mul_comm (P A),
      ← mul_assoc, ENNReal.inv_mul_cancel hE0 (measure_ne_top _ _), one_mul]
  refine ⟨hc, (Indep_iff _ _ _).2 (fun t1 t2 h1 h2 => ?_)⟩
  have e : E ∩ (t1 ∩ t2) = t1 ∩ (t2 ∩ E) := by
    ext ω; simp only [Set.mem_inter_iff]; tauto
  rw [hc t1 h1, cond_apply hE, cond_apply hE, e,
    (Indep_iff _ _ _).1 hind t1 (t2 ∩ E) h1 (MeasurableSet.inter h2 hEG), Set.inter_comm E t2]
  ring

/-- The filtration shifted by `a`. -/
def l1b_filt {Ω : Type} {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ℕ mΩ) (a : ℕ) :
    Filtration ℕ mΩ where
  seq k := 𝓕 (a + k)
  mono' i j hij := 𝓕.mono (by omega)
  le' k := 𝓕.le (a + k)

lemma l1b_Emeas {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (j k : ℕ) :
    MeasurableSet[S.𝓕 (j + 1 + k)] {ω | z ≤ S.D j ω} :=
  S.𝓕.mono (by omega) _ (S.meas j measurableSet_Ici)

lemma l1b_Emeas' {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (j : ℕ) :
    MeasurableSet {ω | z ≤ S.D j ω} :=
  measurableSet_le measurable_const (l1_D_meas S j)

lemma l1b_PE {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (j : ℕ) :
    S.P {ω | z ≤ S.D j ω} = μ (Set.Ici z) := by
  have h1 := Measure.map_apply (μ := S.P) (l1_D_meas S j) (measurableSet_Ici (a := z))
  rw [S.law j] at h1
  exact h1.symm

lemma l1b_law {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (j : ℕ)
    (hE0 : S.P {ω | z ≤ S.D j ω} ≠ 0) (k : ℕ) :
    (S.P[|{ω | z ≤ S.D j ω}]).map (S.D (j + 1 + k)) = μ := by
  have hf := l1b_cond_facts S.P (S.indep (j + 1 + k)) _ (l1b_Emeas S z j k)
    (l1b_Emeas' S z j) hE0
  ext B hB
  rw [Measure.map_apply (l1_D_meas S _) hB, hf.1 _ ⟨B, hB, rfl⟩,
    ← Measure.map_apply (l1_D_meas S _) hB, S.law]

lemma l1b_indep {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (j : ℕ)
    (hE0 : S.P {ω | z ≤ S.D j ω} ≠ 0) (k : ℕ) :
    Indep (MeasurableSpace.comap (S.D (j + 1 + k)) inferInstance) (S.𝓕 (j + 1 + k))
      (S.P[|{ω | z ≤ S.D j ω}]) :=
  (l1b_cond_facts S.P (S.indep (j + 1 + k)) _ (l1b_Emeas S z j k)
    (l1b_Emeas' S z j) hE0).2

/-- The environment after a clearing demand on date `j`: condition on `D_j ≥ z` and restart the
clock at `j + 1`. -/
noncomputable def l1b_env {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (j : ℕ)
    (hE0 : S.P {ω | z ≤ S.D j ω} ≠ 0) : DemandEnv μ where
  Ω := S.Ω
  mΩ := S.mΩ
  P := S.P[|{ω | z ≤ S.D j ω}]
  isProb := cond_isProbabilityMeasure hE0
  𝓕 := l1b_filt S.𝓕 (j + 1)
  D := fun k => S.D (j + 1 + k)
  meas := fun k => S.meas (j + 1 + k)
  law := fun k => l1b_law S z j hE0 k
  indep := fun k => l1b_indep S z j hE0 k

/-- The policy run from date `j + 1` on, in the conditional environment. -/
noncomputable def l1b_pol {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (z : ℝ) (j : ℕ)
    (hE0 : S.P {ω | z ≤ S.D j ω} ≠ 0) : Policy (l1b_env S z j hE0) where
  y := fun k => π.y (j + 1 + k)
  adapted := fun k => π.adapted (j + 1 + k)

/-- Realized cost of period `t` as an extended nonnegative number. -/
noncomputable def l1b_c {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (m : ℕ) (h p w : ℝ)
    (ω : S.Ω) (t : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t)

/-- The cycle cost of the conditional environment, times `P(D_j ≥ z)`, is the expected cost of
the cycle that starts at `j + 1` on the event `D_j ≥ z`. -/
lemma l1b_cyc_cond {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (m : ℕ) (hm : 1 ≤ m)
    (h p w z : ℝ) (hz : 0 ≤ z) (hyz : ∀ t ω, π.y t ω ≤ z) (j : ℕ)
    (hE0 : S.P {ω | z ≤ S.D j ω} ≠ 0) :
    S.P {ω | z ≤ S.D j ω} *
      ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => (l1b_env S z j hE0).D k ω) z 0),
        ENNReal.ofReal (periodCost m h p w (fun k => (l1b_env S z j hE0).D k ω)
          (fun k => (l1b_pol S π z j hE0).y k ω) t) ∂(l1b_env S z j hE0).P =
    ∫⁻ ω, (if z ≤ S.D j ω then l1b_CC (fun k => S.D k ω) z (l1b_c S π m h p w ω) (j + 1)
      else 0) ∂S.P := by
  set E := {ω | z ≤ S.D j ω} with hEdef
  have hE : MeasurableSet E := l1b_Emeas' S z j
  show S.P E * ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S.D (j + 1 + k) ω) z 0),
      ENNReal.ofReal (periodCost m h p w (fun k => S.D (j + 1 + k) ω)
        (fun k => π.y (j + 1 + k) ω) t) ∂(S.P[|E]) = _
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hE0 (measure_ne_top _ _), one_mul]
  have hR : ∫⁻ ω, (if z ≤ S.D j ω then l1b_CC (fun k => S.D k ω) z (l1b_c S π m h p w ω) (j + 1)
      else 0) ∂S.P =
      ∫⁻ ω in E, l1b_CC (fun k => S.D k ω) z (l1b_c S π m h p w ω) (j + 1) ∂S.P := by
    rw [← lintegral_indicator hE]
    refine lintegral_congr (fun ω => ?_)
    by_cases hω : z ≤ S.D j ω
    · rw [if_pos hω, Set.indicator_of_mem (show ω ∈ E from hω)]
    · rw [if_neg hω, Set.indicator_of_notMem (show ω ∉ E from hω)]
  rw [hR]
  refine setLIntegral_congr_fun hE (fun ω hω => ?_)
  have hω' : z ≤ S.D j ω := hω
  have hCL : clearingLength (fun k => S.D (j + 1 + k) ω) z 0 =
      clearingLength (fun k => S.D k ω) z (j + 1) := l1_CL_shift (fun k => S.D k ω) z (j + 1)
  have h0 : preInv m (fun k => S.D k ω) (fun k => π.y k ω) (j + 1) = fun _ => 0 :=
    l1_reset m _ _ j (le_trans (l1_stock_bounds m hm _ _ z hz (fun t => hyz t ω) j).2 hω')
  have hpc : ∀ t, periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) (j + 1 + t) =
      periodCost m h p w (fun k => S.D (j + 1 + k) ω) (fun k => π.y (j + 1 + k) ω) t :=
    fun t => l1_periodCost_shift m h p w _ _ (j + 1) h0 t
  unfold l1b_CC l1b_c
  rw [hCL]
  exact Finset.sum_congr rfl (fun t _ => by rw [hpc t])

/-! # Package LB, part b: the completion bound, `α > 0`, and the lower bound -/

/-! ## Boxes of consecutive demands (copied from L3Base) -/

theorem l1b_box {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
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

/-- `P(D_k, ..., D_{k+r-1} < z) = μ(D < z)^r`. -/
lemma l1b_box_low {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k r : ℕ)
    (z : ℝ) : S.P {ω | ∀ j < r, S.D (k + j) ω < z} = μ (Set.Iio z) ^ r := by
  have := (l1b_box S.P μ (fun n => S.𝓕 (k + n)) (fun a b hab => S.𝓕.mono (by omega))
    (fun n => S.D (k + n)) (fun n => (S.meas (k + n)).mono (S.𝓕.mono (by omega)) le_rfl)
    (fun n => S.𝓕.le _) (fun n => S.indep (k + n)) (fun n => S.law (k + n))
    (fun _ => Set.Iio z) (fun _ => measurableSet_Iio) r).2
  simpa [Finset.prod_const, Finset.card_range] using this

/-- `{D_k < z, …, D_{k+M-1} < z} ∈ 𝓕_{k+M}`. -/
theorem l1b_A_meas {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (k M : ℕ) :
    MeasurableSet[S.𝓕 (k + M)] {ω | ∀ i < M, S.D (k + i) ω < z} := by
  have hset : {ω | ∀ i < M, S.D (k + i) ω < z} =
      ⋂ i ∈ Finset.range M, S.D (k + i) ⁻¹' Set.Iio z := by
    ext ω; simp
  rw [hset]
  refine Finset.measurableSet_biInter _ (fun i hi => ?_)
  have hi' : i < M := Finset.mem_range.1 hi
  exact S.𝓕.mono (by omega) _ ((S.meas (k + i)) measurableSet_Iio)

/-! ## Positivity of `α` (copied from L3) -/

/-- `μ(D < z*) ≤ p / (p + h)`. -/
lemma l1b_Iio_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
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

theorem l1b_alpha_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) : 0 < (μ (Set.Ici (nvTarget μ h p))).toReal := by
  have h1 := l1b_Iio_le μ hμ h p hh hp
  have h2 : (μ (Set.Iio (nvTarget μ h p))).toReal + (μ (Set.Ici (nvTarget μ h p))).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measure_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici, Set.Iio_union_Ici,
      measure_univ, ENNReal.toReal_one]
  have h3 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

/-! ## The completion bound -/

/-- Pathwise bound on the cost of a period when targets are at most `z`. -/
lemma l1b_cost_le (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (hw : 0 ≤ w)
    (d y : ℕ → ℝ) (z : ℝ) (hz : 0 ≤ z) (hy : ∀ t, y t ≤ z) (t : ℕ) :
    periodCost m h p w d y t ≤ h * z + w * z + (h + p) * |d t| := by
  have hb := (l1_stock_bounds m hm d y z hz hy t).2
  have he : expiry m d y t ≤ z := by
    refine le_trans ?_ hb
    unfold expiry leftover stockAfterOrder
    refine (min_le_left _ _).trans ?_
    exact Finset.single_le_sum (fun k _ => l1_postInv_nonneg m d y t k)
      (Finset.mem_range.2 (by omega : 0 < m))
  have h1 : max 0 (stockAfterOrder m d y t - d t) ≤ z + |d t| :=
    max_le (by linarith [abs_nonneg (d t)]) (by linarith [neg_abs_le (d t)])
  have h2 : max 0 (d t - stockAfterOrder m d y t) ≤ |d t| :=
    max_le (abs_nonneg _) (by linarith [le_abs_self (d t), l1_stock_nonneg m d y t])
  unfold periodCost
  calc h * max 0 (stockAfterOrder m d y t - d t) + p * max 0 (d t - stockAfterOrder m d y t)
        + w * expiry m d y t ≤ h * (z + |d t|) + p * |d t| + w * z :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 hh)
          (mul_le_mul_of_nonneg_left h2 hp)) (mul_le_mul_of_nonneg_left he hw)
    _ = h * z + w * z + (h + p) * |d t| := by ring

/-- `E[1_B φ(D_t)] = P(B) E φ(D)` for `B ∈ 𝓕 t`. -/
lemma l1b_indep_lint {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (t : ℕ)
    (B : Set S.Ω) (hB : MeasurableSet[S.𝓕 t] B) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ ω, B.indicator (fun ω => φ (S.D t ω)) ω ∂S.P = S.P B * ∫⁻ x, φ x ∂μ := by
  have e : (fun ω => B.indicator (fun ω => φ (S.D t ω)) ω) =
      fun ω => B.indicator (fun _ => (1 : ℝ≥0∞)) ω * φ (S.D t ω) := by
    funext ω
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, one_mul]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
  have hBm : MeasurableSet B := S.𝓕.le t _ hB
  have h1 : Measurable[S.𝓕 t] (B.indicator (fun _ : S.Ω => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hB
  have h2 : Measurable[MeasurableSpace.comap (S.D t) inferInstance] (fun ω => φ (S.D t ω)) :=
    hφ.comp (comap_measurable (S.D t))
  rw [e, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (S.𝓕.le t)
    (l1_D_meas S t).comap_le (S.indep t).symm h1 h2]
  rw [lintegral_indicator_const hBm, one_mul, ← lintegral_map hφ (l1_D_meas S t), S.law t]

lemma l1b_sum_lint_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℕ → Ω → ℝ≥0∞)
    (n : ℕ) : ∑ j ∈ Finset.range n, ∫⁻ ω, f j ω ∂P ≤ ∫⁻ ω, ∑ j ∈ Finset.range n, f j ω ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (add_le_add ih le_rfl).trans (le_lintegral_add _ _)

/-- The expected completion of the cycle running at date `n` is at most `K / α`. -/
lemma l1b_tail {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (π : Policy S)
    (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (hw : 0 ≤ w) (z : ℝ)
    (hz : 0 ≤ z) (hyz : ∀ t ω, π.y t ω ≤ z) (n : ℕ) :
    ∫⁻ ω, l1b_Tl (fun k => S.D k ω) z (l1b_c S π m h p w ω) n ∂S.P ≤
      (∫⁻ x, ENNReal.ofReal (h * z + w * z + (h + p) * |x|) ∂μ) * (1 - μ (Set.Iio z))⁻¹ := by
  set φ : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (h * z + w * z + (h + p) * |x|) with hφdef
  have hφ : Measurable φ := by
    simp only [hφdef]
    fun_prop
  have hterm : ∀ i : ℕ, ∫⁻ ω, (if (∀ k < i + 1, S.D (n + k) ω < z) then
      l1b_c S π m h p w ω (n + (i + 1)) else 0) ∂S.P ≤ (∫⁻ x, φ x ∂μ) * μ (Set.Iio z) ^ i := by
    intro i
    set B := {ω | ∀ k < i + 1, S.D (n + k) ω < z} with hBdef
    have hB : MeasurableSet[S.𝓕 (n + (i + 1))] B := l1b_A_meas S z n (i + 1)
    have hBP : S.P B = μ (Set.Iio z) ^ (i + 1) := l1b_box_low S n (i + 1) z
    calc ∫⁻ ω, (if (∀ k < i + 1, S.D (n + k) ω < z) then
          l1b_c S π m h p w ω (n + (i + 1)) else 0) ∂S.P
        ≤ ∫⁻ ω, B.indicator (fun ω => φ (S.D (n + (i + 1)) ω)) ω ∂S.P := by
          refine lintegral_mono (fun ω => ?_)
          by_cases hω : ∀ k < i + 1, S.D (n + k) ω < z
          · rw [if_pos hω, Set.indicator_of_mem (show ω ∈ B from hω)]
            exact ENNReal.ofReal_le_ofReal
              (l1b_cost_le m hm h p w hh hp hw _ _ z hz (fun t => hyz t ω) _)
          · rw [if_neg hω]; exact zero_le
      _ = S.P B * ∫⁻ x, φ x ∂μ := l1b_indep_lint S _ B hB φ hφ
      _ ≤ (∫⁻ x, φ x ∂μ) * μ (Set.Iio z) ^ i := by
          rw [hBP, mul_comm (μ (Set.Iio z) ^ (i + 1)), pow_succ]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right zero_le prob_le_one) zero_le
  have hmeas : ∀ i : ℕ, AEMeasurable (fun ω => if (∀ k < i + 1, S.D (n + k) ω < z) then
      l1b_c S π m h p w ω (n + (i + 1)) else 0) S.P := by
    intro i
    have hBm : MeasurableSet {ω | ∀ k < i + 1, S.D (n + k) ω < z} :=
      S.𝓕.le _ _ (l1b_A_meas S z n (i + 1))
    have hcm : Measurable (fun ω => l1b_c S π m h p w ω (n + (i + 1))) :=
      ENNReal.measurable_ofReal.comp (l1_periodCost_meas S π m h p w _)
    have e : (fun ω => if (∀ k < i + 1, S.D (n + k) ω < z) then
        l1b_c S π m h p w ω (n + (i + 1)) else 0) =
        {ω | ∀ k < i + 1, S.D (n + k) ω < z}.indicator
          (fun ω => l1b_c S π m h p w ω (n + (i + 1))) := by
      funext ω
      by_cases hω : ∀ k < i + 1, S.D (n + k) ω < z
      · rw [if_pos hω, Set.indicator_of_mem
          (show ω ∈ {ω | ∀ k < i + 1, S.D (n + k) ω < z} from hω)]
      · rw [if_neg hω, Set.indicator_of_notMem
          (show ω ∉ {ω | ∀ k < i + 1, S.D (n + k) ω < z} from hω)]
    rw [e]
    exact (hcm.indicator hBm).aemeasurable
  calc ∫⁻ ω, l1b_Tl (fun k => S.D k ω) z (l1b_c S π m h p w ω) n ∂S.P
      = ∑' i, ∫⁻ ω, (if (∀ k < i + 1, S.D (n + k) ω < z) then
          l1b_c S π m h p w ω (n + (i + 1)) else 0) ∂S.P := lintegral_tsum hmeas
    _ ≤ ∑' i, (∫⁻ x, φ x ∂μ) * μ (Set.Iio z) ^ i := ENNReal.tsum_le_tsum hterm
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-! ## The lower bound -/

theorem l1b_main (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (A : Set ℝ)
    (hAz : A ⊆ Set.Icc 0 (nvTarget μ h p)) (S : DemandEnv μ) (π : Policy S)
    (hy : ∀ t ω, π.y t ω ∈ A) :
    μ (Set.Ici (nvTarget μ h p)) *
      ⨅ (S' : DemandEnv μ) (π' : Policy S') (_ : ∀ t ω, π'.y t ω ∈ A),
        ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S'.D k ω) (nvTarget μ h p) 0),
          ENNReal.ofReal (periodCost m h p w (fun k => S'.D k ω) (fun k => π'.y k ω) t) ∂S'.P
      ≤ avgCost S m h p w π.y := by
  have hα0' : μ (Set.Ici (nvTarget μ h p)) ≠ 0 :=
    (ENNReal.toReal_pos_iff.1 (l1b_alpha_pos μ hμ h p hh hp)).1.ne'
  have hIio' : 1 - μ (Set.Iio (nvTarget μ h p)) = μ (Set.Ici (nvTarget μ h p)) := by
    rw [← Set.compl_Ici, prob_compl_eq_one_sub measurableSet_Ici,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  set z := nvTarget μ h p with hzdef
  set Cyc := ⨅ (S' : DemandEnv μ) (π' : Policy S') (_ : ∀ t ω, π'.y t ω ∈ A),
        ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S'.D k ω) z 0),
          ENNReal.ofReal (periodCost m h p w (fun k => S'.D k ω) (fun k => π'.y k ω) t) ∂S'.P
    with hCyc
  set α := μ (Set.Ici z) with hαdef
  have hyz : ∀ t ω, π.y t ω ≤ z := fun t ω => (hAz (hy t ω)).2
  have hα1 : α ≤ 1 := prob_le_one
  set K := ∫⁻ x, ENNReal.ofReal (h * z + w * z + (h + p) * |x|) ∂μ with hKdef
  have hKT : K ≠ ⊤ := by
    have hi : Integrable (fun x => h * z + w * z + (h + p) * |x|) μ :=
      (integrable_const _).add (hint.abs.const_mul _)
    exact hi.lintegral_lt_top.ne
  -- the first cycle
  have hstart : Cyc ≤ ∫⁻ ω, l1b_CC (fun k => S.D k ω) z (l1b_c S π m h p w ω) 0 ∂S.P := by
    refine (iInf_le_of_le S (iInf_le_of_le π (iInf_le _ hy))).trans (le_of_eq ?_)
    refine lintegral_congr (fun ω => ?_)
    unfold l1b_CC l1b_c
    simp only [zero_add]
  -- the cycles that start after a clearing demand
  have hcyc : ∀ j, α * Cyc ≤ ∫⁻ ω, (if z ≤ S.D j ω then
      l1b_CC (fun k => S.D k ω) z (l1b_c S π m h p w ω) (j + 1) else 0) ∂S.P := by
    intro j
    have hE : S.P {ω | z ≤ S.D j ω} = α := l1b_PE S z j
    have hE0 : S.P {ω | z ≤ S.D j ω} ≠ 0 := hE ▸ hα0'
    rw [← l1b_cyc_cond S π m hm h p w z hz.le hyz j hE0, hE]
    exact mul_le_mul_of_nonneg_left (iInf_le_of_le (l1b_env S z j hE0)
      (iInf_le_of_le (l1b_pol S π z j hE0) (iInf_le _ (fun t ω => hy (j + 1 + t) ω)))) zero_le
  -- the completion
  have htail : ∀ n, ∫⁻ ω, l1b_Tl (fun k => S.D k ω) z (l1b_c S π m h p w ω) n ∂S.P ≤
      K * α⁻¹ := by
    intro n
    rw [← hIio']
    exact l1b_tail S π m hm h p w hh.le hp.le hw z hz.le hyz n
  -- the bound for each horizon
  have key : ∀ n : ℕ, ((n : ℝ≥0∞) + 1) * (α * Cyc) ≤
      ∫⁻ ω, ∑ t ∈ Finset.range (n + 1), l1b_c S π m h p w ω t ∂S.P + K * α⁻¹ := by
    intro n
    have hmeas : Measurable (fun ω => ∑ t ∈ Finset.range (n + 1), l1b_c S π m h p w ω t) :=
      Finset.measurable_sum _
        (fun t _ => ENNReal.measurable_ofReal.comp (l1_periodCost_meas S π m h p w t))
    calc ((n : ℝ≥0∞) + 1) * (α * Cyc) = α * Cyc + ∑ j ∈ Finset.range n, α * Cyc := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ Cyc + ∑ j ∈ Finset.range n, ∫⁻ ω, (if z ≤ S.D j ω then
            l1b_CC (fun k => S.D k ω) z (l1b_c S π m h p w ω) (j + 1) else 0) ∂S.P :=
          add_le_add (mul_le_of_le_one_left zero_le hα1) (Finset.sum_le_sum (fun j _ => hcyc j))
      _ ≤ ∫⁻ ω, l1b_CC (fun k => S.D k ω) z (l1b_c S π m h p w ω) 0 ∂S.P +
            ∫⁻ ω, ∑ j ∈ Finset.range n, (if z ≤ S.D j ω then
              l1b_CC (fun k => S.D k ω) z (l1b_c S π m h p w ω) (j + 1) else 0) ∂S.P :=
          add_le_add hstart (l1b_sum_lint_le S.P _ n)
      _ ≤ ∫⁻ ω, (l1b_CC (fun k => S.D k ω) z (l1b_c S π m h p w ω) 0 +
            ∑ j ∈ Finset.range n, (if z ≤ S.D j ω then
              l1b_CC (fun k => S.D k ω) z (l1b_c S π m h p w ω) (j + 1) else 0)) ∂S.P :=
          le_lintegral_add _ _
      _ ≤ ∫⁻ ω, (∑ t ∈ Finset.range (n + 1), l1b_c S π m h p w ω t +
            l1b_Tl (fun k => S.D k ω) z (l1b_c S π m h p w ω) n) ∂S.P :=
          lintegral_mono (fun ω => l1b_path (fun k => S.D k ω) z (l1b_c S π m h p w ω) n)
      _ = ∫⁻ ω, ∑ t ∈ Finset.range (n + 1), l1b_c S π m h p w ω t ∂S.P +
            ∫⁻ ω, l1b_Tl (fun k => S.D k ω) z (l1b_c S π m h p w ω) n ∂S.P :=
          lintegral_add_left hmeas _
      _ ≤ _ := add_le_add le_rfl (htail n)
  -- divide by the horizon and pass to the limit
  have hKa : K * α⁻¹ ≠ ⊤ := ENNReal.mul_ne_top hKT (ENNReal.inv_ne_top.2 hα0')
  have key' : ∀ n : ℕ, 1 ≤ n → α * Cyc ≤ (n : ℝ≥0∞)⁻¹ *
      ∫⁻ ω, ∑ t ∈ Finset.range n, l1b_c S π m h p w ω t ∂S.P + (n : ℝ≥0∞)⁻¹ * (K * α⁻¹) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := key k
    have hn0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hnT : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← mul_add]
    calc α * Cyc = ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * (((k + 1 : ℕ) : ℝ≥0∞) * (α * Cyc)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 hnT, one_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          push_cast
          exact h1
  show α * Cyc ≤ limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ *
    ∫⁻ ω, ∑ t ∈ Finset.range n, l1b_c S π m h p w ω t ∂S.P) atTop
  refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * (K * α⁻¹)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hKa)
    simpa using this
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞)⁻¹ * (K * α⁻¹) < ε :=
    (tendsto_order.1 hlim).2 ε (by exact_mod_cast hε)
  have hev2 : ∀ᶠ n : ℕ in atTop, α * Cyc - ε ≤ (n : ℝ≥0∞)⁻¹ *
      ∫⁻ ω, ∑ t ∈ Finset.range n, l1b_c S π m h p w ω t ∂S.P := by
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    rw [tsub_le_iff_right]
    exact (key' n hn1).trans (add_le_add le_rfl hn.le)
  exact tsub_le_iff_right.1 (le_limsup_of_frequently_le' hev2.frequently)

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (A : Set ℝ)
    (hAz : A ⊆ Set.Icc 0 (nvTarget μ h p)) (S : DemandEnv μ) (π : Policy S)
    (hy : ∀ t ω, π.y t ω ∈ A) :
    μ (Set.Ici (nvTarget μ h p)) *
      ⨅ (S' : DemandEnv μ) (π' : Policy S') (_ : ∀ t ω, π'.y t ω ∈ A),
        ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S'.D k ω) (nvTarget μ h p) 0),
          ENNReal.ofReal (periodCost m h p w (fun k => S'.D k ω) (fun k => π'.y k ω) t) ∂S'.P
      ≤ avgCost S m h p w π.y :=
  l1b_main μ hμ hint m hm h p w hh hp hw hz A hAz S π hy
