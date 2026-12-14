-- Prove2me | solution 1 for PerishableInventory.stationary_policy_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:51.361639+00:00
-- url     : https://prove2.me/submissions/cbedeafd-75de-45c0-8552-19577f4fca9a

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

/-! # Package U: `stationary_policy_admissible`

The admissible store runs the targets of the stationary policy on the dates `t ≥ 0`, starting
empty. After the first clearing demand both stores are empty and coincide, so the extra cost is at
most the cost of the periods before it, whose expectations are summable. -/

/-! ## The no-clearing probability -/

/-- `μ(D < z*) ≤ p / (p + h)`. -/
lemma l1u_Iio_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p : ℝ) :
    μ (Set.Iio (nvTarget μ h p)) ≤ ENNReal.ofReal (p / (p + h)) := by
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

/-- The no-clearing probability `q = μ(D < z*)` is below one. -/
lemma l1u_q_lt_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) : μ (Set.Iio (nvTarget μ h p)) < 1 := by
  refine (l1u_Iio_le μ hμ h p).trans_lt ?_
  rw [ENNReal.ofReal_lt_one, div_lt_one (by linarith)]
  linarith

/-! ## Pathwise facts -/

/-- Buckets of a stationary policy are nonnegative. -/
lemma l1u_x_nonneg_aux {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) :
    ∀ n k : ℕ, m ≤ k + 1 + n → ∀ t ω, 0 ≤ π.x t ω k := by
  intro n
  induction n with
  | zero =>
    intro k hk t ω
    have hd := π.dyn (t - 1) ω
    rw [sub_add_cancel] at hd
    rw [hd]
    simp only [ageStock]
    rw [if_neg (by omega)]
  | succ n ih =>
    intro k hk t ω
    have hd := π.dyn (t - 1) ω
    rw [sub_add_cancel] at hd
    rw [hd]
    simp only [ageStock]
    split_ifs with hk1
    · unfold leftover
      refine le_min ?_ (le_max_left _ _)
      unfold postOrder
      split_ifs
      · exact add_nonneg (ih (k + 1) (by omega) _ _) (le_max_left _ _)
      · exact ih (k + 1) (by omega) _ _
    · exact le_rfl

lemma l1u_x_nonneg {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) (ω : π.Ω)
    (k : ℕ) : 0 ≤ π.x t ω k :=
  l1u_x_nonneg_aux π m k (by omega) t ω

/-- A clearing demand empties the stationary store. -/
lemma l1u_x_reset {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) (ω : π.Ω)
    (hc : π.stock t ω ≤ π.D t ω) : π.x (t + 1) ω = fun _ => 0 := by
  rw [π.dyn t ω]
  funext k
  simp only [ageStock]
  split_ifs with hk
  · unfold leftover
    have hv : ∀ j, 0 ≤ postOrder m (π.x t ω) (π.y t ω) j := fun j =>
      l1_postOrder_nonneg m _ (fun i => l1u_x_nonneg π t ω i) _ j
    have hsum : ∑ j ∈ Finset.range (k + 1 + 1), postOrder m (π.x t ω) (π.y t ω) j ≤
        π.D t ω := by
      refine le_trans ?_ hc
      unfold StationaryPolicy.stock
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun j _ _ => hv j)
    rw [max_eq_left (by linarith)]
    exact le_antisymm (min_le_right _ _) (le_min (hv _) le_rfl)
  · rfl

/-- After a clearing demand on date `j`, the stationary store and the store that starts empty
at date `0` hold the same stock. -/
lemma l1u_couple {μ : Measure ℝ} {m : ℕ} (hm : 1 ≤ m) (π : StationaryPolicy μ m) (z : ℝ)
    (hz : 0 ≤ z) (ω : π.Ω) (hyz : ∀ i : ℕ, π.y (i : ℤ) ω ≤ z)
    (hsz : ∀ t, π.stock t ω ≤ z) (j : ℕ) (hj : z ≤ π.D (j : ℤ) ω) (k : ℕ) :
    π.x ((j + 1 + k : ℕ) : ℤ) ω =
      preInv m (fun i => π.D (i : ℤ) ω) (fun i => π.y (i : ℤ) ω) (j + 1 + k) := by
  induction k with
  | zero =>
    have h1 : π.x ((j : ℤ) + 1) ω = fun _ => 0 := l1u_x_reset π (j : ℤ) ω ((hsz _).trans hj)
    have h2 : preInv m (fun i => π.D (i : ℤ) ω) (fun i => π.y (i : ℤ) ω) (j + 1) =
        fun _ => 0 :=
      l1_reset m (fun i => π.D (i : ℤ) ω) (fun i => π.y (i : ℤ) ω) j
        ((l1_stock_bounds m hm (fun i => π.D (i : ℤ) ω) (fun i => π.y (i : ℤ) ω) z hz
          hyz j).2.trans hj)
    have e : ((j + 1 + 0 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
    rw [e, h1, add_zero, h2]
  | succ k ih =>
    have e : ((j + 1 + (k + 1) : ℕ) : ℤ) = ((j + 1 + k : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [e, π.dyn _ ω, ih]
    rfl

/-- When the stocks agree, the two stores have the same period cost. -/
lemma l1u_cost_eq {μ : Measure ℝ} {m : ℕ} (h p w : ℝ) (π : StationaryPolicy μ m) (ω : π.Ω)
    (t : ℕ)
    (hx : π.x (t : ℤ) ω = preInv m (fun i => π.D (i : ℤ) ω) (fun i => π.y (i : ℤ) ω) t) :
    periodCost m h p w (fun i => π.D (i : ℤ) ω) (fun i => π.y (i : ℤ) ω) t =
      h * max 0 (π.stock t ω - π.D t ω) + p * max 0 (π.D t ω - π.stock t ω) +
        w * π.expiryAt t ω := by
  unfold periodCost stockAfterOrder expiry postInv StationaryPolicy.stock
    StationaryPolicy.expiryAt
  rw [hx]

/-- With targets in `[0, z]`, the cost of a period is at most `(h + w) z + (h + p) |d_t|`. -/
lemma l1u_cost_bound (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (hw : 0 ≤ w)
    (d y : ℕ → ℝ) (z : ℝ) (hz : 0 ≤ z) (hy0 : ∀ t, 0 ≤ y t) (hyz : ∀ t, y t ≤ z) (t : ℕ) :
    periodCost m h p w d y t ≤ (h + w) * z + (h + p) * |d t| := by
  obtain ⟨hY1, hY2⟩ := l1_stock_bounds m hm d y z hz hyz t
  have hY0 : 0 ≤ stockAfterOrder m d y t := (hy0 t).trans hY1
  have hE1 : expiry m d y t ≤ postInv m d y t 0 := by
    unfold expiry leftover; exact min_le_left _ _
  have hE2 : postInv m d y t 0 ≤ stockAfterOrder m d y t := by
    unfold stockAfterOrder
    exact Finset.single_le_sum (fun k _ => l1_postInv_nonneg m d y t k)
      (Finset.mem_range.2 (by omega))
  have ha : max 0 (stockAfterOrder m d y t - d t) ≤ z + |d t| :=
    max_le (by linarith [abs_nonneg (d t)]) (by linarith [neg_abs_le (d t)])
  have hb : max 0 (d t - stockAfterOrder m d y t) ≤ |d t| :=
    max_le (abs_nonneg _) (by linarith [le_abs_self (d t)])
  have h1 := mul_le_mul_of_nonneg_left ha hh
  have h2 := mul_le_mul_of_nonneg_left hb hp
  have h3 := mul_le_mul_of_nonneg_left (hE1.trans (hE2.trans hY2)) hw
  unfold periodCost
  linarith

/-- Pathwise comparison: before the first clearing demand the admissible cost is at most
`(h + w) z + (h + p) |D_t|`; after it, it equals the stationary cost. -/
lemma l1u_pointwise {μ : Measure ℝ} {m : ℕ} (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hw : 0 ≤ w) (π : StationaryPolicy μ m) (z : ℝ) (hz : 0 ≤ z)
    (hy0 : ∀ t ω, 0 ≤ π.y t ω) (hyz : ∀ t ω, π.y t ω ≤ z) (hsz : ∀ t ω, π.stock t ω ≤ z)
    (t : ℕ) (ω : π.Ω) :
    ENNReal.ofReal (periodCost m h p w (fun i => π.D (i : ℤ) ω) (fun i => π.y (i : ℤ) ω) t) ≤
      ENNReal.ofReal (h * max 0 (π.stock t ω - π.D t ω) + p * max 0 (π.D t ω - π.stock t ω) +
        w * π.expiryAt t ω) +
      {ω | ∀ j < t, π.D (j : ℤ) ω < z}.indicator
        (fun ω => ENNReal.ofReal ((h + w) * z + (h + p) * |π.D (t : ℤ) ω|)) ω := by
  by_cases hB : ω ∈ {ω | ∀ j < t, π.D (j : ℤ) ω < z}
  · rw [Set.indicator_of_mem hB]
    refine le_trans ?_ le_add_self
    exact ENNReal.ofReal_le_ofReal (l1u_cost_bound m hm h p w hh hp hw
      (fun i => π.D (i : ℤ) ω) (fun i => π.y (i : ℤ) ω) z hz (fun i => hy0 _ _)
      (fun i => hyz _ _) t)
  · rw [Set.indicator_of_notMem hB, add_zero]
    simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hB
    obtain ⟨j, hj, hjz⟩ := hB
    obtain ⟨k, rfl⟩ : ∃ k, t = j + 1 + k := ⟨t - j - 1, by omega⟩
    rw [l1u_cost_eq h p w π ω _
      (l1u_couple hm π z hz ω (fun i => hyz _ _) (fun s => hsz s ω) j hjz k)]

/-! ## No clearing demand before date `t` -/

lemma l1u_B_succ {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (z : ℝ) (t : ℕ) :
    {ω | ∀ j < t + 1, π.D (j : ℤ) ω < z} =
      {ω | ∀ j < t, π.D (j : ℤ) ω < z} ∩ π.D (t : ℤ) ⁻¹' Set.Iio z := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio]
  constructor
  · intro hω
    exact ⟨fun j hj => hω j (by omega), hω t (by omega)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact h1 j hj
    · exact h2

lemma l1u_B_zero {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (z : ℝ) :
    {ω | ∀ j < (0 : ℕ), π.D (j : ℤ) ω < z} = Set.univ := by
  ext ω; simp

lemma l1u_B_meas {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (z : ℝ) (t : ℕ) :
    MeasurableSet[π.𝓕 (t : ℤ)] {ω | ∀ j < t, π.D (j : ℤ) ω < z} := by
  induction t with
  | zero => rw [l1u_B_zero]; exact MeasurableSet.univ
  | succ t ih =>
    rw [l1u_B_succ]
    have hle : π.𝓕 (t : ℤ) ≤ π.𝓕 ((t + 1 : ℕ) : ℤ) := π.𝓕.mono (by push_cast; omega)
    have hD : Measurable[π.𝓕 ((t + 1 : ℕ) : ℤ)] (π.D (t : ℤ)) := by
      have := π.meas_D (t : ℤ)
      rwa [show ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 by push_cast; ring]
    exact (hle _ ih).inter (hD measurableSet_Iio)

/-- The probability of no clearing demand before date `t` is `q ^ t`. -/
lemma l1u_B_prob {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (z : ℝ) (t : ℕ) :
    π.P {ω | ∀ j < t, π.D (j : ℤ) ω < z} = (μ (Set.Iio z)) ^ t := by
  induction t with
  | zero => rw [l1u_B_zero]; simp
  | succ t ih =>
    rw [l1u_B_succ, Set.inter_comm]
    have hDm : Measurable (π.D (t : ℤ)) := (π.meas_D _).mono (π.𝓕.le _) le_rfl
    have hind := (Indep_iff _ _ _).1 (π.indep (t : ℤ)) (π.D (t : ℤ) ⁻¹' Set.Iio z)
      {ω | ∀ j < t, π.D (j : ℤ) ω < z} ⟨Set.Iio z, measurableSet_Iio, rfl⟩ (l1u_B_meas π z t)
    have hq : π.P (π.D (t : ℤ) ⁻¹' Set.Iio z) = μ (Set.Iio z) := by
      rw [← Measure.map_apply hDm measurableSet_Iio, π.law]
    rw [hind, ih, hq, pow_succ']

/-- A function of `D_t` on an event of date `t` factors in expectation. -/
lemma l1u_ind_integral {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ)
    (B : Set π.Ω) (hBm : MeasurableSet[π.𝓕 t] B) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω, B.indicator (fun ω => G (π.D t ω)) ω ∂π.P = π.P B * ∫⁻ x, G x ∂μ := by
  have hDm : Measurable (π.D t) := (π.meas_D _).mono (π.𝓕.le _) le_rfl
  have e : (fun ω => B.indicator (fun ω => G (π.D t ω)) ω) =
      fun ω => B.indicator (fun _ => (1 : ℝ≥0∞)) ω * G (π.D t ω) := by
    funext ω
    by_cases hω : ω ∈ B
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  have hf : Measurable[π.𝓕 t] (B.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hBm
  have hg : Measurable[MeasurableSpace.comap (π.D t) inferInstance]
      (fun ω => G (π.D t ω)) := hG.comp (comap_measurable _)
  rw [e, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (π.𝓕.le _)
    hDm.comap_le (π.indep t).symm hf hg, lintegral_indicator_const (π.𝓕.le _ _ hBm), one_mul,
    ← lintegral_map hG hDm, π.law]

/-! ## Stationarity of the period cost -/

/-- Cost of a period as a function of (pre-order stock, target, demand). -/
noncomputable def l1u_Φ (m : ℕ) (h p w : ℝ) (q : (ℕ → ℝ) × ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (h * max 0 (∑ k ∈ Finset.range m, postOrder m q.1 q.2.1 k - q.2.2) +
    p * max 0 (q.2.2 - ∑ k ∈ Finset.range m, postOrder m q.1 q.2.1 k) +
    w * leftover (postOrder m q.1 q.2.1) q.2.2 0)

lemma l1u_Φ_meas (m : ℕ) (h p w : ℝ) : Measurable (l1u_Φ m h p w) := by
  have hs : Measurable
      (fun q : (ℕ → ℝ) × ℝ × ℝ => ∑ k ∈ Finset.range m, postOrder m q.1 q.2.1 k) :=
    Finset.measurable_sum _
      (fun k _ => (l1_postOrder_meas m k).comp (measurable_fst.prodMk measurable_snd.fst))
  have hd : Measurable (fun q : (ℕ → ℝ) × ℝ × ℝ => q.2.2) := measurable_snd.snd
  have he : Measurable
      (fun q : (ℕ → ℝ) × ℝ × ℝ => leftover (postOrder m q.1 q.2.1) q.2.2 0) :=
    (l1_leftover_meas 0).comp (((l1_postOrder_fun_meas m).comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  unfold l1u_Φ
  exact ENNReal.measurable_ofReal.comp
    (((measurable_const.mul (measurable_const.max (hs.sub hd))).add
      (measurable_const.mul (measurable_const.max (hd.sub hs)))).add (measurable_const.mul he))

lemma l1u_Φ_eq {μ : Measure ℝ} {m : ℕ} (h p w : ℝ) (π : StationaryPolicy μ m) (t : ℤ)
    (ω : π.Ω) :
    ENNReal.ofReal (h * max 0 (π.stock t ω - π.D t ω) + p * max 0 (π.D t ω - π.stock t ω) +
      w * π.expiryAt t ω) = l1u_Φ m h p w (π.x t ω, π.y t ω, π.D t ω) := rfl

/-- Expectations of functions of `(x_t, y_t, D_t)` do not depend on `t`. -/
lemma l1u_stat {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m)
    (Φ : (ℕ → ℝ) × ℝ × ℝ → ℝ≥0∞) (hΦ : Measurable Φ) (t : ℤ) :
    ∫⁻ ω, Φ (π.x t ω, π.y t ω, π.D t ω) ∂π.P = ∫⁻ ω, Φ (π.x 0 ω, π.y 0 ω, π.D 0 ω) ∂π.P := by
  have hx : ∀ s, Measurable (π.x s) := fun s => (π.meas_x s).mono (π.𝓕.le s) le_rfl
  have hy : ∀ s, Measurable (π.y s) := fun s => (π.meas_y s).mono (π.𝓕.le s) le_rfl
  have hD : ∀ s, Measurable (π.D s) := fun s => (π.meas_D s).mono (π.𝓕.le (s + 1)) le_rfl
  have hF : Measurable (fun ω (s : ℤ) => (π.x (s + t) ω, π.y (s + t) ω, π.D (s + t) ω)) :=
    measurable_pi_lambda _ (fun s => (hx _).prodMk ((hy _).prodMk (hD _)))
  have hF0 : Measurable (fun ω (s : ℤ) => (π.x s ω, π.y s ω, π.D s ω)) :=
    measurable_pi_lambda _ (fun s => (hx _).prodMk ((hy _).prodMk (hD _)))
  have hΨ : Measurable (fun q : ℤ → (ℕ → ℝ) × ℝ × ℝ => Φ (q 0)) :=
    hΦ.comp (measurable_pi_apply 0)
  have h1 : ∫⁻ ω, Φ (π.x t ω, π.y t ω, π.D t ω) ∂π.P =
      ∫⁻ q, Φ (q 0) ∂(π.P.map
        (fun ω (s : ℤ) => (π.x (s + t) ω, π.y (s + t) ω, π.D (s + t) ω))) := by
    rw [lintegral_map hΨ hF]
    simp only [zero_add]
  rw [h1, π.stationary t, lintegral_map hΨ hF0]

/-! ## The finite-horizon bound -/

/-- `E ∑_{t<n} c°_t ≤ n E c_0 + K / (1 - q)`, with `K = E[(h + w) z + (h + p) |D|]`. -/
lemma l1u_sum_bound {μ : Measure ℝ} {m : ℕ} (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hw : 0 ≤ w) (π : StationaryPolicy μ m) (z : ℝ) (hz : 0 ≤ z)
    (hy0 : ∀ t ω, 0 ≤ π.y t ω) (hyz : ∀ t ω, π.y t ω ≤ z) (hsz : ∀ t ω, π.stock t ω ≤ z)
    (n : ℕ) :
    ∫⁻ ω, ∑ t ∈ Finset.range n,
      ENNReal.ofReal (periodCost m h p w (fun i => π.D (i : ℤ) ω) (fun i => π.y (i : ℤ) ω) t)
        ∂π.P ≤
    n * ∫⁻ ω, l1u_Φ m h p w (π.x 0 ω, π.y 0 ω, π.D 0 ω) ∂π.P +
      (1 - μ (Set.Iio z))⁻¹ * ∫⁻ x, ENNReal.ofReal ((h + w) * z + (h + p) * |x|) ∂μ := by
  have hG : Measurable (fun x : ℝ => ENNReal.ofReal ((h + w) * z + (h + p) * |x|)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul measurable_abs))
  have hx : ∀ s, Measurable (π.x s) := fun s => (π.meas_x s).mono (π.𝓕.le s) le_rfl
  have hy : ∀ s, Measurable (π.y s) := fun s => (π.meas_y s).mono (π.𝓕.le s) le_rfl
  have hD : ∀ s, Measurable (π.D s) := fun s => (π.meas_D s).mono (π.𝓕.le (s + 1)) le_rfl
  have hΦt : ∀ t : ℕ, Measurable (fun ω => l1u_Φ m h p w
      (π.x (t : ℤ) ω, π.y (t : ℤ) ω, π.D (t : ℤ) ω)) :=
    fun t => (l1u_Φ_meas m h p w).comp ((hx _).prodMk ((hy _).prodMk (hD _)))
  have hIt : ∀ t : ℕ, Measurable ({ω | ∀ j < t, π.D (j : ℤ) ω < z}.indicator
      (fun ω => ENNReal.ofReal ((h + w) * z + (h + p) * |π.D (t : ℤ) ω|))) :=
    fun t => (hG.comp (hD _)).indicator (π.𝓕.le _ _ (l1u_B_meas π z t))
  calc ∫⁻ ω, ∑ t ∈ Finset.range n,
      ENNReal.ofReal (periodCost m h p w (fun i => π.D (i : ℤ) ω) (fun i => π.y (i : ℤ) ω) t)
        ∂π.P
      ≤ ∫⁻ ω, ∑ t ∈ Finset.range n, (l1u_Φ m h p w (π.x (t : ℤ) ω, π.y (t : ℤ) ω,
          π.D (t : ℤ) ω) + {ω | ∀ j < t, π.D (j : ℤ) ω < z}.indicator
          (fun ω => ENNReal.ofReal ((h + w) * z + (h + p) * |π.D (t : ℤ) ω|)) ω) ∂π.P := by
        refine lintegral_mono (fun ω => Finset.sum_le_sum (fun t _ => ?_))
        exact l1u_pointwise hm h p w hh hp hw π z hz hy0 hyz hsz t ω
    _ = ∑ t ∈ Finset.range n, (∫⁻ ω, l1u_Φ m h p w (π.x (t : ℤ) ω, π.y (t : ℤ) ω,
          π.D (t : ℤ) ω) ∂π.P + ∫⁻ ω, {ω | ∀ j < t, π.D (j : ℤ) ω < z}.indicator
          (fun ω => ENNReal.ofReal ((h + w) * z + (h + p) * |π.D (t : ℤ) ω|)) ω ∂π.P) := by
        have hmeas : ∀ t ∈ Finset.range n, Measurable (fun ω => l1u_Φ m h p w
            (π.x (t : ℤ) ω, π.y (t : ℤ) ω, π.D (t : ℤ) ω) +
            {ω | ∀ j < t, π.D (j : ℤ) ω < z}.indicator
            (fun ω => ENNReal.ofReal ((h + w) * z + (h + p) * |π.D (t : ℤ) ω|)) ω) :=
          fun t _ => (hΦt t).add (hIt t)
        rw [lintegral_finsetSum _ hmeas]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [lintegral_add_left (hΦt t)]
    _ = ∑ t ∈ Finset.range n, (∫⁻ ω, l1u_Φ m h p w (π.x 0 ω, π.y 0 ω, π.D 0 ω) ∂π.P +
          μ (Set.Iio z) ^ t * ∫⁻ x, ENNReal.ofReal ((h + w) * z + (h + p) * |x|) ∂μ) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [l1u_stat π _ (l1u_Φ_meas m h p w) (t : ℤ),
          l1u_ind_integral π (t : ℤ) _ (l1u_B_meas π z t) _ hG, l1u_B_prob]
    _ ≤ n * ∫⁻ ω, l1u_Φ m h p w (π.x 0 ω, π.y 0 ω, π.D 0 ω) ∂π.P +
          (1 - μ (Set.Iio z))⁻¹ * ∫⁻ x, ENNReal.ofReal ((h + w) * z + (h + p) * |x|) ∂μ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_mul]
        gcongr
        rw [← ENNReal.tsum_geometric]
        exact ENNReal.sum_le_tsum _

/-! ## The long-run average -/

theorem l1u_main (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (A : Set ℝ)
    (hAz : A ⊆ Set.Icc 0 (nvTarget μ h p)) (π : StationaryPolicy μ m)
    (hY : ∀ t ω, π.y t ω ∈ A ∧ 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p) :
    limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑ t ∈ Finset.range n,
      ENNReal.ofReal (periodCost m h p w (fun k => π.D (k : ℤ) ω) (fun k => π.y (k : ℤ) ω) t)
        ∂π.P) atTop ≤
      ∫⁻ ω, ENNReal.ofReal (h * max 0 (π.stock 0 ω - π.D 0 ω) +
          p * max 0 (π.D 0 ω - π.stock 0 ω) + w * π.expiryAt 0 ω) ∂π.P := by
  set z := nvTarget μ h p with hzdef
  have hq : μ (Set.Iio z) < 1 := l1u_q_lt_one μ hμ h p hh hp
  set K := ∫⁻ x, ENNReal.ofReal ((h + w) * z + (h + p) * |x|) ∂μ with hKdef
  have hK : K ≠ ⊤ := by
    have hi : Integrable (fun x : ℝ => (h + w) * z + (h + p) * |x|) μ :=
      (integrable_const _).add (hint.abs.const_mul _)
    exact hi.lintegral_lt_top.ne
  set C0 := ∫⁻ ω, ENNReal.ofReal (h * max 0 (π.stock 0 ω - π.D 0 ω) +
      p * max 0 (π.D 0 ω - π.stock 0 ω) + w * π.expiryAt 0 ω) ∂π.P with hC0
  set M := (1 - μ (Set.Iio z))⁻¹ * K with hMdef
  have hM : M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hq).ne') hK
  have hy0 : ∀ t ω, 0 ≤ π.y t ω := fun t ω => (hAz (hY t ω).1).1
  have hyz : ∀ t ω, π.y t ω ≤ z := fun t ω => (hAz (hY t ω).1).2
  have hsz : ∀ t ω, π.stock t ω ≤ z := fun t ω => (hY t ω).2.2
  have hbound : ∀ n : ℕ, 1 ≤ n → (n : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑ t ∈ Finset.range n,
      ENNReal.ofReal (periodCost m h p w (fun k => π.D (k : ℤ) ω) (fun k => π.y (k : ℤ) ω) t)
        ∂π.P ≤ C0 + (n : ℝ≥0∞)⁻¹ * M := by
    intro n hn
    have hs := l1u_sum_bound hm h p w hh.le hp.le hw π z hz.le hy0 hyz hsz n
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    calc (n : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑ t ∈ Finset.range n,
        ENNReal.ofReal (periodCost m h p w (fun k => π.D (k : ℤ) ω) (fun k => π.y (k : ℤ) ω) t)
          ∂π.P ≤ (n : ℝ≥0∞)⁻¹ * (n * C0 + M) := by gcongr; exact hs
      _ = C0 + (n : ℝ≥0∞)⁻¹ * M := by
        rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n),
          one_mul]
  have htend : Tendsto (fun n : ℕ => C0 + (n : ℝ≥0∞)⁻¹ * M) atTop (𝓝 C0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * M) atTop (𝓝 (0 * M)) :=
      ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hM)
    rw [zero_mul] at h1
    simpa using tendsto_const_nhds.add h1
  calc limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑ t ∈ Finset.range n,
      ENNReal.ofReal (periodCost m h p w (fun k => π.D (k : ℤ) ω) (fun k => π.y (k : ℤ) ω) t)
        ∂π.P) atTop ≤ limsup (fun n : ℕ => C0 + (n : ℝ≥0∞)⁻¹ * M) atTop :=
        limsup_le_limsup (eventually_atTop.2 ⟨1, hbound⟩)
    _ = C0 := htend.limsup_eq

/-! ## The admissible policy -/

/-- The demand environment of a stationary policy on the dates `t ≥ 0`. -/
noncomputable def l1u_env {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) :
    DemandEnv μ where
  Ω := π.Ω
  mΩ := π.mΩ
  P := π.P
  isProb := π.isProb
  𝓕 := ⟨fun k => π.𝓕 (k : ℤ), fun a b hab => π.𝓕.mono (Nat.cast_le.2 hab),
    fun k => π.𝓕.le _⟩
  D := fun k => π.D (k : ℤ)
  meas := fun t => by
    show Measurable[π.𝓕 ((t + 1 : ℕ) : ℤ)] (π.D (t : ℤ))
    rw [Nat.cast_succ]
    exact π.meas_D _
  law := fun t => π.law _
  indep := fun t => π.indep _

/-- The stationary targets on the dates `t ≥ 0`, used from an empty store. -/
noncomputable def l1u_pol {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) :
    Policy (l1u_env π) where
  y := fun k => π.y (k : ℤ)
  adapted := fun t => π.meas_y _

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (A : Set ℝ)
    (hAz : A ⊆ Set.Icc 0 (nvTarget μ h p)) (π : StationaryPolicy μ m)
    (hY : ∀ t ω, π.y t ω ∈ A ∧ 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p) :
    ∃ (S : DemandEnv μ) (π' : Policy S), (∀ t ω, π'.y t ω ∈ A) ∧
      avgCost S m h p w π'.y ≤
        ∫⁻ ω, ENNReal.ofReal (h * max 0 (π.stock 0 ω - π.D 0 ω) +
          p * max 0 (π.D 0 ω - π.stock 0 ω) + w * π.expiryAt 0 ω) ∂π.P := by
  refine ⟨l1u_env π, l1u_pol π, fun _ _ => (hY _ _).1, ?_⟩
  exact l1u_main μ hμ hint m hm h p w hh hp hw hz A hAz π hY
