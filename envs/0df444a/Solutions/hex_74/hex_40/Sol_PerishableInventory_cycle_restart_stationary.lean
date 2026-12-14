-- Prove2me | solution 1 for PerishableInventory.cycle_restart_stationary
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:50.624126+00:00
-- url     : https://prove2.me/submissions/35d169df-5e0d-4956-a171-74e936d3b74c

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

/-! # Canonical form of an admissible policy (Lemma 1, package R)

For an admissible policy with targets in a measurable set `A`, let `ρ_k` be the joint law of
(history before `k`, target on `k`), with the history padded by `(0, 0)`. The canonical policy
draws the target on `k` from a representation of the conditional kernel of `ρ_k` (values outside
`A`, a null set, are moved to a point of `A`). By induction on `k` the histories have the same
laws under both policies, hence so do the whole (target, demand) sequences, and the cost through
the first clearing demand, a measurable function of that sequence, has the same expectation.
All helper names carry the prefix `l1r_`. -/

/-! ## The canonical side -/

lemma l1r_hist_congr (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (ω₁ ω₂ : ℕ → ℝ × unitInterval) :
    ∀ k, (∀ i < k, ω₁ i = ω₂ i) → l1_hist f ω₁ k = l1_hist f ω₂ k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [l1_hist]
    rw [ih (fun i hi => hk i (by omega)), hk k (by omega)]

lemma l1r_hist_meas (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (hf : ∀ k, Measurable (Function.uncurry (f k))) :
    ∀ k, Measurable (fun ω : ℕ → ℝ × unitInterval => l1_hist f ω k) := by
  intro k
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 : Measurable (fun ω : ℕ → ℝ × unitInterval => f k (l1_hist f ω k) (ω k).2) :=
      (hf k).comp (ih.prodMk (measurable_pi_apply k).snd)
    have h2 : Measurable (fun ω : ℕ → ℝ × unitInterval => (ω k).1) :=
      (measurable_pi_apply k).fst
    exact measurable_update'.comp (ih.prodMk (h1.prodMk h2))

lemma l1r_target_meas (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (hf : ∀ k, Measurable (Function.uncurry (f k))) (k : ℕ) :
    Measurable (fun ω : ℕ → ℝ × unitInterval => l1_target f ω k) :=
  (hf k).comp ((l1r_hist_meas f hf k).prodMk (measurable_pi_apply k).snd)

/-- Extension of a tuple on `range k` to a full canonical sample. -/
noncomputable def l1r_ext (k : ℕ) (r : (i : Finset.range k) → ℝ × unitInterval) :
    ℕ → ℝ × unitInterval :=
  fun i => if hi : i ∈ Finset.range k then r ⟨i, hi⟩ else (0, 0)

lemma l1r_ext_meas (k : ℕ) : Measurable (l1r_ext k) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  unfold l1r_ext
  by_cases hi : i ∈ Finset.range k
  · simp only [dif_pos hi]; exact measurable_pi_apply _
  · simp only [dif_neg hi]; exact measurable_const

/-- Under the canonical law, the history before `k` is independent of the date `k` sample. -/
lemma l1r_canon_indep (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (hf : ∀ k, Measurable (Function.uncurry (f k))) (k : ℕ) :
    (l1_P μ).map (fun ω => (l1_hist f ω k, ω k)) =
      ((l1_P μ).map (fun ω => l1_hist f ω k)).prod (μ.prod (volume : Measure unitInterval)) := by
  have hiid : iIndepFun (fun i (ω : ℕ → ℝ × unitInterval) => ω i) (l1_P μ) := by
    unfold l1_P
    exact iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right]; simp
  have h2 := hiid.indepFun_finset (Finset.range k) {k} hdisj (fun i => measurable_pi_apply i)
  have hG : Measurable (fun r => l1_hist f (l1r_ext k r) k) :=
    (l1r_hist_meas f hf k).comp (l1r_ext_meas k)
  have hE : Measurable (fun r : (i : ({k} : Finset ℕ)) → ℝ × unitInterval =>
      r ⟨k, Finset.mem_singleton_self k⟩) := measurable_pi_apply _
  have h3 := h2.comp hG hE
  have heq1 : (fun r => l1_hist f (l1r_ext k r) k) ∘
      (fun (ω : ℕ → ℝ × unitInterval) (i : Finset.range k) => ω i) =
      fun ω => l1_hist f ω k := by
    funext ω
    simp only [Function.comp]
    refine l1r_hist_congr f _ _ k (fun i hi => ?_)
    unfold l1r_ext
    rw [dif_pos (Finset.mem_range.2 hi)]
  have heq2 : (fun r : (i : ({k} : Finset ℕ)) → ℝ × unitInterval =>
      r ⟨k, Finset.mem_singleton_self k⟩) ∘
      (fun (ω : ℕ → ℝ × unitInterval) (i : ({k} : Finset ℕ)) => ω i) = fun ω => ω k := by
    funext ω; rfl
  rw [heq1, heq2] at h3
  rw [h3.map_prod_eq_prod_map_map (l1r_hist_meas f hf k).aemeasurable
    (measurable_pi_apply k).aemeasurable]
  congr 1
  unfold l1_P
  exact Measure.infinitePi_map_eval _ k

/-! ## The admissible side -/

/-- History of an admissible policy before date `k`, padded with `(0, 0)`. -/
noncomputable def l1r_H {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (k : ℕ) (ω : S.Ω) :
    ℕ → ℝ × ℝ :=
  fun i => if i < k then (π.y i ω, S.D i ω) else (0, 0)

lemma l1r_H_meas {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (k : ℕ) :
    Measurable[S.𝓕 k] (l1r_H S π k) := by
  let _ : MeasurableSpace S.Ω := S.𝓕 k
  refine measurable_pi_lambda _ (fun i => ?_)
  unfold l1r_H
  by_cases hi : i < k
  · simp only [if_pos hi]
    exact ((π.adapted i).mono (S.𝓕.mono hi.le) le_rfl).prodMk
      ((S.meas i).mono (S.𝓕.mono (Nat.succ_le_of_lt hi)) le_rfl)
  · simp only [if_neg hi]; exact measurable_const

lemma l1r_H_meas' {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (k : ℕ) :
    Measurable (l1r_H S π k) :=
  (l1r_H_meas S π k).mono (S.𝓕.le k) le_rfl

lemma l1r_y_meas' {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (k : ℕ) :
    Measurable (π.y k) :=
  (π.adapted k).mono (S.𝓕.le k) le_rfl

/-- The demand of date `k` is independent of the history and target of date `k`. -/
lemma l1r_S_indep {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (π : Policy S)
    (k : ℕ) :
    S.P.map (fun ω => ((l1r_H S π k ω, π.y k ω), S.D k ω)) =
      (S.P.map (fun ω => (l1r_H S π k ω, π.y k ω))).prod μ := by
  have hW : Measurable[S.𝓕 k] (fun ω => (l1r_H S π k ω, π.y k ω)) :=
    (l1r_H_meas S π k).prodMk (π.adapted k)
  have hind : IndepFun (fun ω => (l1r_H S π k ω, π.y k ω)) (S.D k) S.P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (S.indep k).symm hW.comap_le
  rw [hind.map_prod_eq_prod_map_map ((l1r_H_meas' S π k).prodMk (l1r_y_meas' S π k)).aemeasurable
    (l1_D_meas S k).aemeasurable, S.law k]

/-- The history after date `k` is the history before `k` updated at `k`. -/
lemma l1r_H_succ {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (k : ℕ) (ω : S.Ω) :
    l1r_H S π (k + 1) ω = Function.update (l1r_H S π k ω) k (π.y k ω, S.D k ω) := by
  funext i
  unfold l1r_H
  rw [Function.update_apply]
  by_cases hik : i = k
  · subst hik; simp
  · have : i < k + 1 ↔ i < k := by omega
    simp [hik, this]

lemma l1r_H_zero {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) :
    l1r_H S π 0 = fun _ _ => (0, 0) := by
  funext ω i
  simp [l1r_H]

/-! ## Disintegration and one step of the induction -/

/-- Null modification of a representation: if `ρ` puts no mass on targets outside `A`, the
representation of its conditional kernel with values outside `A` moved to `a₀` still
disintegrates `ρ`. -/
lemma l1r_rep {X : Type*} [MeasurableSpace X] (ρ : Measure (X × ℝ)) [IsProbabilityMeasure ρ]
    (A : Set ℝ) (hA : MeasurableSet A) (hρA : ρ (Set.univ ×ˢ Aᶜ) = 0)
    (f0 : X → unitInterval → ℝ) (hf0m : Measurable (Function.uncurry f0))
    (hf0 : ∀ a, (volume : Measure unitInterval).map (f0 a) = ρ.condKernel a)
    (g : X → unitInterval → ℝ) (hg : ∀ a u, f0 a u ∈ A → g a u = f0 a u)
    (B : Set (X × ℝ)) (hB : MeasurableSet B) :
    ρ B = ∫⁻ a, volume {u : unitInterval | (a, g a u) ∈ B} ∂ρ.fst := by
  have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
  have hnull : ∀ᵐ a ∂ρ.fst, ρ.condKernel a Aᶜ = 0 := by
    have h1 : ρ (Set.univ ×ˢ Aᶜ) = ∫⁻ a, ρ.condKernel a Aᶜ ∂ρ.fst := by
      conv_lhs => rw [← hdis]
      rw [Measure.compProd_apply (MeasurableSet.univ.prod hA.compl)]
      congr 1
      funext a
      congr 1
      ext x
      simp
    rw [hρA] at h1
    exact (lintegral_eq_zero_iff (ρ.condKernel.measurable_coe hA.compl)).1 h1.symm
  conv_lhs => rw [← hdis]
  rw [Measure.compProd_apply hB]
  refine lintegral_congr_ae ?_
  filter_upwards [hnull] with a ha
  rw [← hf0 a, Measure.map_apply hf0m.of_uncurry_left (measurable_prodMk_left hB)]
  rw [← hf0 a, Measure.map_apply hf0m.of_uncurry_left hA.compl] at ha
  have hae : ∀ᵐ u ∂(volume : Measure unitInterval), f0 a u ∈ A := by
    rw [ae_iff]
    exact ha
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [hae] with u hu
  simp only [Set.mem_preimage, hg a u hu]

/-- One step of the induction: drawing the target from the representation and an independent
demand reproduces the joint law of (history, target) times the demand law. -/
lemma l1r_step {X : Type*} [MeasurableSpace X] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ρ : Measure (X × ℝ)) [IsProbabilityMeasure ρ] (ν : Measure X) [IsProbabilityMeasure ν]
    (g : X → unitInterval → ℝ) (hg : Measurable (Function.uncurry g))
    (hρ : ∀ B : Set (X × ℝ), MeasurableSet B →
      ρ B = ∫⁻ a, volume {u : unitInterval | (a, g a u) ∈ B} ∂ν) :
    (ν.prod (μ.prod (volume : Measure unitInterval))).map
      (fun q => ((q.1, g q.1 q.2.2), q.2.1)) = ρ.prod μ := by
  have hΨ : Measurable (fun q : X × (ℝ × unitInterval) => ((q.1, g q.1 q.2.2), q.2.1)) :=
    (measurable_fst.prodMk (hg.comp (measurable_fst.prodMk measurable_snd.snd))).prodMk
      measurable_snd.fst
  refine (Measure.prod_eq (fun B C hB hC => ?_)).symm
  rw [Measure.map_apply hΨ (hB.prod hC), Measure.prod_apply (hΨ (hB.prod hC))]
  have hT : MeasurableSet {p : X × unitInterval | (p.1, g p.1 p.2) ∈ B} :=
    (measurable_fst.prodMk hg) hB
  have hsec : ∀ a, Prod.mk a ⁻¹'
      ((fun q : X × (ℝ × unitInterval) => ((q.1, g q.1 q.2.2), q.2.1)) ⁻¹' (B ×ˢ C)) =
      C ×ˢ (Prod.mk a ⁻¹' {p : X × unitInterval | (p.1, g p.1 p.2) ∈ B}) := by
    intro a
    ext ⟨d, u⟩
    simp [and_comm]
  simp_rw [hsec, Measure.prod_prod]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hT), hρ B hB, mul_comm]
  rfl

/-! ## The laws of the histories and of the whole sequences -/

/-- The laws of the histories agree for every date. -/
lemma l1r_law_hist {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (π : Policy S)
    (g : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (hg : ∀ k, Measurable (Function.uncurry (g k)))
    (hρ : ∀ k (B : Set ((ℕ → ℝ × ℝ) × ℝ)), MeasurableSet B →
      S.P.map (fun ω => (l1r_H S π k ω, π.y k ω)) B =
        ∫⁻ a, volume {u : unitInterval | (a, g k a u) ∈ B} ∂(S.P.map (l1r_H S π k))) :
    ∀ k, S.P.map (l1r_H S π k) = (l1_P μ).map (fun ω => l1_hist g ω k) := by
  intro k
  induction k with
  | zero =>
    rw [l1r_H_zero]
    have h0 : (fun ω : ℕ → ℝ × unitInterval => l1_hist g ω 0) = fun _ _ => (0, 0) := rfl
    rw [h0, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  | succ k ih =>
    have hW : Measurable (fun ω => (l1r_H S π k ω, π.y k ω)) :=
      (l1r_H_meas' S π k).prodMk (l1r_y_meas' S π k)
    have hΦ : Measurable
        (fun q : ((ℕ → ℝ × ℝ) × ℝ) × ℝ => Function.update q.1.1 k (q.1.2, q.2)) :=
      measurable_update'.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have : IsProbabilityMeasure (S.P.map (fun ω => (l1r_H S π k ω, π.y k ω))) :=
      Measure.isProbabilityMeasure_map hW.aemeasurable
    have : IsProbabilityMeasure (S.P.map (l1r_H S π k)) :=
      Measure.isProbabilityMeasure_map (l1r_H_meas' S π k).aemeasurable
    have hS : S.P.map (l1r_H S π (k + 1)) =
        ((S.P.map (fun ω => (l1r_H S π k ω, π.y k ω))).prod μ).map
          (fun q : ((ℕ → ℝ × ℝ) × ℝ) × ℝ => Function.update q.1.1 k (q.1.2, q.2)) := by
      rw [← l1r_S_indep S π k, Measure.map_map hΦ (hW.prodMk (l1_D_meas S k))]
      congr 1
      funext ω
      exact l1r_H_succ S π k ω
    have hΨ : Measurable (fun q : (ℕ → ℝ × ℝ) × (ℝ × unitInterval) =>
        ((q.1, g k q.1 q.2.2), q.2.1)) :=
      (measurable_fst.prodMk ((hg k).comp (measurable_fst.prodMk measurable_snd.snd))).prodMk
        measurable_snd.fst
    have hJ : Measurable (fun ω : ℕ → ℝ × unitInterval => (l1_hist g ω k, ω k)) :=
      (l1r_hist_meas g hg k).prodMk (measurable_pi_apply k)
    have hC : (l1_P μ).map (fun ω => l1_hist g ω (k + 1)) =
        (((S.P.map (l1r_H S π k)).prod (μ.prod (volume : Measure unitInterval))).map
          (fun q => ((q.1, g k q.1 q.2.2), q.2.1))).map
          (fun q : ((ℕ → ℝ × ℝ) × ℝ) × ℝ => Function.update q.1.1 k (q.1.2, q.2)) := by
      rw [ih, ← l1r_canon_indep μ g hg k, Measure.map_map hΨ hJ, Measure.map_map hΦ (hΨ.comp hJ)]
      rfl
    rw [hS, hC, l1r_step μ _ _ (g k) (hg k) (hρ k)]

/-- The joint laws of the whole (target, demand) sequences agree. -/
lemma l1r_law_seq {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (π : Policy S)
    (g : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (hg : ∀ k, Measurable (Function.uncurry (g k)))
    (hH : ∀ k, S.P.map (l1r_H S π k) = (l1_P μ).map (fun ω => l1_hist g ω k)) :
    S.P.map (fun ω k => (π.y k ω, S.D k ω)) =
      (l1_P μ).map (fun ω k => (l1_target g ω k, (ω k).1)) := by
  have hZ : Measurable (fun ω k => (π.y k ω, S.D k ω)) :=
    measurable_pi_lambda _ (fun k => (l1r_y_meas' S π k).prodMk (l1_D_meas S k))
  have hZ' : Measurable (fun (ω : ℕ → ℝ × unitInterval) k => (l1_target g ω k, (ω k).1)) :=
    measurable_pi_lambda _ (fun k => (l1r_target_meas g hg k).prodMk (measurable_pi_apply k).fst)
  have key : ∀ I : Finset ℕ,
      ((l1_P μ).map (fun ω k => (l1_target g ω k, (ω k).1))).map I.restrict =
        (S.P.map (fun ω k => (π.y k ω, S.D k ω))).map I.restrict := by
    intro I
    obtain ⟨k, hk⟩ : ∃ k, ∀ i ∈ I, i < k :=
      ⟨I.sup id + 1, fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
    have e1 : I.restrict ∘ (fun ω k => (π.y k ω, S.D k ω)) = I.restrict ∘ l1r_H S π k := by
      funext ω i
      simp [Finset.restrict, l1r_H, hk i i.2]
    have e2 : I.restrict ∘ (fun (ω : ℕ → ℝ × unitInterval) k => (l1_target g ω k, (ω k).1)) =
        I.restrict ∘ (fun ω => l1_hist g ω k) := by
      funext ω i
      simp only [Function.comp, Finset.restrict]
      rw [l1_hist_lt g ω k i (hk i i.2)]
    rw [Measure.map_map (Finset.measurable_restrict I) hZ', e2,
      ← Measure.map_map (Finset.measurable_restrict I) (l1r_hist_meas g hg k),
      ← hH k, Measure.map_map (Finset.measurable_restrict I) (l1r_H_meas' S π k), ← e1,
      ← Measure.map_map (Finset.measurable_restrict I) hZ]
  exact IsProjectiveLimit.unique
    (P := fun I => (S.P.map (fun ω k => (π.y k ω, S.D k ω))).map I.restrict) (fun I => rfl) key

/-! ## The cycle cost as a function of the sequence, and the main result -/

lemma l1r_N_meas (z : ℝ) : Measurable (fun x : ℕ → ℝ => clearingLength x z 0) := by
  have hL : ∀ t, MeasurableSet {x : ℕ → ℝ | t < clearingLength x z 0} := by
    intro t
    have e : {x : ℕ → ℝ | t < clearingLength x z 0} =
        (⋃ j, {x : ℕ → ℝ | z ≤ x j}) ∩ ⋂ i ∈ Finset.range t, {x : ℕ → ℝ | x i < z} := by
      ext x
      simp only [Set.mem_ofPred_eq, l1_lt_CL_iff, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_iInter, Finset.mem_range]
    rw [e]
    exact (MeasurableSet.iUnion (fun j => measurableSet_le measurable_const
      (measurable_pi_apply j))).inter (Finset.measurableSet_biInter _
        (fun i _ => measurableSet_lt (measurable_pi_apply i) measurable_const))
  refine measurable_to_countable' (fun n => ?_)
  cases n with
  | zero =>
    have e : (fun x : ℕ → ℝ => clearingLength x z 0) ⁻¹' {0} =
        {x : ℕ → ℝ | 0 < clearingLength x z 0}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      omega
    rw [e]
    exact (hL 0).compl
  | succ n =>
    have e : (fun x : ℕ → ℝ => clearingLength x z 0) ⁻¹' {n + 1} =
        {x : ℕ → ℝ | n < clearingLength x z 0} \ {x : ℕ → ℝ | n + 1 < clearingLength x z 0} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      omega
    rw [e]
    exact (hL n).diff (hL (n + 1))

/-- Cost through the first clearing demand as a function of the (target, demand) sequence. -/
noncomputable def l1r_F (m : ℕ) (h p w z : ℝ) (s : ℕ → ℝ × ℝ) : ℝ≥0∞ :=
  ∑ t ∈ Finset.range (clearingLength (fun k => (s k).2) z 0),
    ENNReal.ofReal (periodCost m h p w (fun k => (s k).2) (fun k => (s k).1) t)

lemma l1r_F_meas (m : ℕ) (h p w z : ℝ) : Measurable (l1r_F m h p w z) := by
  have hd : Measurable (fun s : ℕ → ℝ × ℝ => fun k => (s k).2) :=
    measurable_pi_lambda _ (fun k => (measurable_pi_apply k).snd)
  have hy : Measurable (fun s : ℕ → ℝ × ℝ => fun k => (s k).1) :=
    measurable_pi_lambda _ (fun k => (measurable_pi_apply k).fst)
  have hN : Measurable (fun s : ℕ → ℝ × ℝ => clearingLength (fun k => (s k).2) z 0) :=
    (l1r_N_meas z).comp hd
  have hG : Measurable (fun q : (ℕ → ℝ × ℝ) × ℕ => ∑ t ∈ Finset.range q.2,
      ENNReal.ofReal (periodCost m h p w (fun k => (q.1 k).2) (fun k => (q.1 k).1) t)) := by
    refine measurable_from_prod_countable_left (fun n => ?_)
    have hc : ∀ t, Measurable (fun x : ℕ → ℝ × ℝ =>
        ENNReal.ofReal (periodCost m h p w (fun k => (x k).2) (fun k => (x k).1) t)) := by
      intro t
      have h1 := (l1_periodCost_seq_meas m h p w t).comp (hd.prodMk hy)
      have h2 := ENNReal.measurable_ofReal.comp h1
      exact h2
    exact Finset.measurable_sum (f := fun t (x : ℕ → ℝ × ℝ) =>
      ENNReal.ofReal (periodCost m h p w (fun k => (x k).2) (fun k => (x k).1) t))
      (Finset.range n) (fun t _ => hc t)
  have hP : Measurable (fun s : ℕ → ℝ × ℝ => (s, clearingLength (fun k => (s k).2) z 0)) :=
    measurable_id.prodMk hN
  have e : l1r_F m h p w z = (fun q : (ℕ → ℝ × ℝ) × ℕ => ∑ t ∈ Finset.range q.2,
      ENNReal.ofReal (periodCost m h p w (fun k => (q.1 k).2) (fun k => (q.1 k).1) t)) ∘
      (fun s : ℕ → ℝ × ℝ => (s, clearingLength (fun k => (s k).2) z 0)) := by
    funext s
    unfold l1r_F
    rfl
  rw [e]
  exact hG.comp hP

/-- (R) Every admissible policy has a canonical form with the same expected cycle cost. -/
theorem l1_canonical (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (h p w z : ℝ)
    (A : Set ℝ) (hA : MeasurableSet A) (S : DemandEnv μ) (π : Policy S)
    (hy : ∀ t ω, π.y t ω ∈ A) :
    ∃ f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ,
      (∀ k, Measurable (Function.uncurry (f k))) ∧ (∀ k a u, f k a u ∈ A) ∧
      l1_cyc μ m h p w z f =
        ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S.D k ω) z 0),
          ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P := by
  classical
  obtain ⟨ω₀⟩ : Nonempty S.Ω := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have h1 := measure_univ (μ := S.P)
    rw [Set.univ_eq_empty_iff.2 hc, measure_empty] at h1
    exact zero_ne_one h1
  have ha₀ : π.y 0 ω₀ ∈ A := hy 0 ω₀
  have hW : ∀ k, Measurable (fun ω => (l1r_H S π k ω, π.y k ω)) := fun k =>
    (l1r_H_meas' S π k).prodMk (l1r_y_meas' S π k)
  have hprob : ∀ k, IsProbabilityMeasure (S.P.map (fun ω => (l1r_H S π k ω, π.y k ω))) :=
    fun k => Measure.isProbabilityMeasure_map (hW k).aemeasurable
  have hrep : ∀ k, ∃ f0 : (ℕ → ℝ × ℝ) → unitInterval → ℝ, Measurable (Function.uncurry f0) ∧
      ∀ a, (volume : Measure unitInterval).map (f0 a) =
        (S.P.map (fun ω => (l1r_H S π k ω, π.y k ω))).condKernel a :=
    fun k => Kernel.exists_measurable_map_eq_unitInterval _
  choose f0 hf0m hf0 using hrep
  let g : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ := fun k a u =>
    if f0 k a u ∈ A then f0 k a u else π.y 0 ω₀
  have hgm : ∀ k, Measurable (Function.uncurry (g k)) := by
    intro k
    have e : Function.uncurry (g k) = fun q => if Function.uncurry (f0 k) q ∈ A then
        Function.uncurry (f0 k) q else π.y 0 ω₀ := rfl
    rw [e]
    exact Measurable.ite (hf0m k hA) (hf0m k) measurable_const
  have hgA : ∀ k a u, g k a u ∈ A := by
    intro k a u
    simp only [g]
    split_ifs with h1
    · exact h1
    · exact ha₀
  have hρ : ∀ k (B : Set ((ℕ → ℝ × ℝ) × ℝ)), MeasurableSet B →
      S.P.map (fun ω => (l1r_H S π k ω, π.y k ω)) B =
        ∫⁻ a, volume {u : unitInterval | (a, g k a u) ∈ B} ∂(S.P.map (l1r_H S π k)) := by
    intro k B hB
    have hA0 : S.P.map (fun ω => (l1r_H S π k ω, π.y k ω)) (Set.univ ×ˢ Aᶜ) = 0 := by
      rw [Measure.map_apply (hW k) (MeasurableSet.univ.prod hA.compl)]
      have e : (fun ω => (l1r_H S π k ω, π.y k ω)) ⁻¹' (Set.univ ×ˢ Aᶜ) = ∅ := by
        ext ω
        simp [hy k ω]
      rw [e, measure_empty]
    have hfst : (S.P.map (fun ω => (l1r_H S π k ω, π.y k ω))).fst = S.P.map (l1r_H S π k) :=
      Measure.fst_map_prodMk (l1r_y_meas' S π k)
    rw [← hfst]
    exact l1r_rep _ A hA hA0 (f0 k) (hf0m k) (hf0 k) (g k) (fun a u hu => by simp [g, hu]) B hB
  refine ⟨g, hgm, hgA, ?_⟩
  have hH := l1r_law_hist S π g hgm hρ
  have hseq := l1r_law_seq S π g hgm hH
  have hZ : Measurable (fun ω k => (π.y k ω, S.D k ω)) :=
    measurable_pi_lambda _ (fun k => (l1r_y_meas' S π k).prodMk (l1_D_meas S k))
  have hZ' : Measurable (fun (ω : ℕ → ℝ × unitInterval) k => (l1_target g ω k, (ω k).1)) :=
    measurable_pi_lambda _ (fun k => (l1r_target_meas g hgm k).prodMk (measurable_pi_apply k).fst)
  have e1 : l1_cyc μ m h p w z g = ∫⁻ s, l1r_F m h p w z s
      ∂((l1_P μ).map (fun ω k => (l1_target g ω k, (ω k).1))) := by
    rw [lintegral_map (l1r_F_meas m h p w z) hZ']
    rfl
  have e2 : (∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S.D k ω) z 0),
      ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P) =
      ∫⁻ s, l1r_F m h p w z s ∂(S.P.map (fun ω k => (π.y k ω, S.D k ω))) := by
    rw [lintegral_map (l1r_F_meas m h p w z) hZ]
    rfl
  rw [e1, e2, hseq]

/-! # Z: the stationary restart of a canonical cycle policy (internal lemma `l1_stationary`)

Steps 2 and 3 of the proof of Lemma 1. On the two-sided sample space `ℤ → ℝ × [0, 1]` with the
i.i.d. product law, the canonical cycle policy `f` is restarted after every clearing demand. On
the null set where no clearing demand occurs in the far past, every demand is replaced by `z`.
All helper names carry the prefix `l1z_`. -/

/-! ## Product measures: reindexing, independence of blocks, boxes -/

/-- Reindexing an i.i.d. product along an injective map gives the i.i.d. product. -/
lemma l1z_map_inj {ι α X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    [Nonempty α] (e : α → ι) (he : Function.Injective e) :
    (Measure.infinitePi (fun _ : ι => ν)).map (fun ω a => ω (e a)) =
      Measure.infinitePi (fun _ : α => ν) := by
  classical
  have hmeas : Measurable (fun (ω : ι → X) (a : α) => ω (e a)) :=
    measurable_pi_lambda _ (fun a => measurable_pi_apply (e a))
  have hinv : ∀ a, Function.invFun e (e a) = a := Function.leftInverse_invFun he
  refine Measure.eq_infinitePi _ (fun s t ht => ?_)
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  have hpre : (fun (ω : ι → X) (a : α) => ω (e a)) ⁻¹' (Set.pi (↑s) t) =
      Set.pi (↑(s.map ⟨e, he⟩)) (fun i => t (Function.invFun e i)) := by
    ext ω
    simp [Set.mem_pi, hinv]
  rw [hpre, Measure.infinitePi_pi _ (fun i _ => ht _), Finset.prod_map]
  simp [hinv]

/-- The coordinates of an i.i.d. product are independent. -/
lemma l1z_iIndep {ι X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] :
    iIndepFun (fun (i : ι) (ω : ι → X) => ω i) (Measure.infinitePi (fun _ : ι => ν)) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
  simp only [Measure.infinitePi_map_eval]
  exact Measure.map_id'

/-- Functions of disjoint blocks of coordinates of an i.i.d. product are independent. -/
lemma l1z_indep_blocks {ι X β γ : Type*} [MeasurableSpace X] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : Measure X) [IsProbabilityMeasure ν] (S T : Set ι)
    (hST : Disjoint S T) (F : (ι → X) → β) (G : (ι → X) → γ)
    (hF : Measurable[⨆ i ∈ S, MeasurableSpace.comap (fun ω : ι → X => ω i) inferInstance] F)
    (hG : Measurable[⨆ i ∈ T, MeasurableSpace.comap (fun ω : ι → X => ω i) inferInstance] G) :
    IndepFun F G (Measure.infinitePi (fun _ : ι => ν)) := by
  have hi := (iIndepFun_iff_iIndep _ _ _).1 (l1z_iIndep (ι := ι) ν)
  have h := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hi hST
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h hF.comap_le) hG.comap_le

/-- Measure of a box of low demands. -/
lemma l1z_box {ι : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) (I : Finset ι) :
    Measure.infinitePi (fun _ : ι => μ.prod (volume : Measure unitInterval))
      {ω | ∀ i ∈ I, (ω i).1 < z} = μ (Set.Iio z) ^ I.card := by
  have e : {ω : ι → ℝ × unitInterval | ∀ i ∈ I, (ω i).1 < z} =
      Set.pi (↑I) (fun _ => Set.Iio z ×ˢ (Set.univ : Set unitInterval)) := by
    ext ω; simp [Set.mem_pi]
  rw [e, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iio.prod MeasurableSet.univ)]
  simp [Measure.prod_prod, Finset.prod_const]

lemma l1z_null {α : Type*} [MeasurableSpace α] (Q : Measure α) (S : Set α) (c : ℝ≥0∞)
    (hc : c < 1) (hS : ∀ n : ℕ, Q S ≤ c ^ n) : Q S = 0 :=
  le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 hc) hS) zero_le

/-- `μ(D < z*) ≤ p / (p + h)` (copied from `l3_Iio_le`). -/
lemma l1z_Iio_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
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

lemma l1z_Iio_lt_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) : μ (Set.Iio (nvTarget μ h p)) < 1 := by
  have h1 := l1z_Iio_le μ hμ h p hh hp
  have h2 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (lt_of_le_of_lt h1 h2)

/-- If an `X × [0,1]`-valued variable is independent of `W` and has law `μ ⊗ Leb`, its first
component is independent of the pair of `W` and its second component. -/
lemma l1z_split {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω}
    [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : Ω → ℝ × unitInterval) (W : Ω → Y) (hV : Measurable V) (hW : Measurable W)
    (hVW : IndepFun V W P) (hlaw : P.map V = μ.prod (volume : Measure unitInterval)) :
    IndepFun (fun ω => (V ω).1) (fun ω => (W ω, (V ω).2)) P := by
  have : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hW.aemeasurable
  have hj : P.map (fun ω => (V ω, W ω)) =
      (μ.prod (volume : Measure unitInterval)).prod (P.map W) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hW.aemeasurable).1 hVW, hlaw]
  have hWV : IndepFun W (fun ω => (V ω).2) P := hVW.symm.comp measurable_id measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map hV.fst.aemeasurable (hW.prodMk hV.snd).aemeasurable]
  have e1 : P.map (fun ω => (V ω).1) = μ := by
    rw [show (fun ω => (V ω).1) = Prod.fst ∘ V from rfl, ← Measure.map_map measurable_fst hV,
      hlaw, Measure.map_fst_prod]
    simp
  have e2 : P.map (fun ω => (V ω).2) = (volume : Measure unitInterval) := by
    rw [show (fun ω => (V ω).2) = Prod.snd ∘ V from rfl, ← Measure.map_map measurable_snd hV,
      hlaw, Measure.map_snd_prod]
    simp
  have e3 : P.map (fun ω => (W ω, (V ω).2)) = (P.map W).prod volume := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hV.snd.aemeasurable).1 hWV, e2]
  rw [e1, e3]
  have e4 : (fun ω => ((V ω).1, (W ω, (V ω).2))) =
      (Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc) ∘ (fun ω => (V ω, W ω)) := by
    funext ω; rfl
  rw [e4, ← Measure.map_map ((measurable_id.prodMap measurable_swap).comp
      MeasurableEquiv.prodAssoc.measurable) (hV.prodMk hW), hj,
    ← Measure.map_map (measurable_id.prodMap measurable_swap) MeasurableEquiv.prodAssoc.measurable,
    (measurePreserving_prodAssoc _ _ _).map_eq,
    ← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id, Measure.prod_swap]

/-- Measurability of a function that selects among countably many measurable functions. -/
lemma l1z_meas_sel {Ω β : Type*} [MeasurableSpace β] {M : MeasurableSpace Ω} (K : Ω → ℕ)
    (Y : ℕ → Ω → β) (hK : ∀ j, MeasurableSet[M] {ω | K ω = j})
    (hY : ∀ j, Measurable[M] (Y j)) : Measurable[M] (fun ω => Y (K ω) ω) := by
  intro S hS
  have e : (fun ω => Y (K ω) ω) ⁻¹' S = ⋃ j, {ω | K ω = j} ∩ (Y j) ⁻¹' S := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨K ω, rfl, h⟩, fun ⟨j, hj, h⟩ => hj ▸ h⟩
  rw [e]
  exact MeasurableSet.iUnion (fun j => (hK j).inter (hY j hS))

/-- `measurable_pi_lambda` for an arbitrary measurable space on the domain. -/
lemma l1z_pi_lambda {α δ : Type*} {X : δ → Type*} {M : MeasurableSpace α}
    [∀ a, MeasurableSpace (X a)] (g : α → ∀ a, X a)
    (hg : ∀ a, Measurable[M] (fun c => g c a)) : Measurable[M] g := by
  let _ := M; exact measurable_pi_lambda g hg

/-! ## Canonical histories: congruence and measurability -/

lemma l1z_hist_congr (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (ω₁ ω₂ : ℕ → ℝ × unitInterval) :
    ∀ k, (∀ i < k, ω₁ i = ω₂ i) → l1_hist f ω₁ k = l1_hist f ω₂ k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    simp only [l1_hist]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

lemma l1z_target_congr (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (ω₁ ω₂ : ℕ → ℝ × unitInterval) (k : ℕ) (h : ∀ i < k, ω₁ i = ω₂ i)
    (h2 : (ω₁ k).2 = (ω₂ k).2) : l1_target f ω₁ k = l1_target f ω₂ k := by
  unfold l1_target
  rw [l1z_hist_congr f ω₁ ω₂ k h, h2]

lemma l1z_hist_meas (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (hf : ∀ k, Measurable (Function.uncurry (f k))) :
    ∀ k, Measurable (fun ω : ℕ → ℝ × unitInterval => l1_hist f ω k) := by
  intro k
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hv : Measurable (fun ω : ℕ → ℝ × unitInterval =>
        (f k (l1_hist f ω k) (ω k).2, (ω k).1)) :=
      ((hf k).comp (ih.prodMk (measurable_pi_apply k).snd)).prodMk (measurable_pi_apply k).fst
    refine measurable_pi_lambda _ (fun i => ?_)
    simp only [l1_hist]
    by_cases hik : i = k
    · rw [hik]
      simp only [Function.update_self]
      exact hv
    · simp only [Function.update_of_ne hik]
      exact (measurable_pi_apply i).comp ih

lemma l1z_target_meas (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (hf : ∀ k, Measurable (Function.uncurry (f k))) (k : ℕ) :
    Measurable (fun ω : ℕ → ℝ × unitInterval => l1_target f ω k) :=
  (hf k).comp ((l1z_hist_meas f hf k).prodMk (measurable_pi_apply k).snd)

lemma l1z_targets_meas (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (hf : ∀ k, Measurable (Function.uncurry (f k))) :
    Measurable (fun ω : ℕ → ℝ × unitInterval => l1_target f ω) :=
  measurable_pi_lambda _ (fun k => l1z_target_meas f hf k)

/-! ## The two-sided construction -/

/-- The two-sided sample space: date `t` carries a demand and a uniform draw. -/
abbrev l1z_Om := ℤ → ℝ × unitInterval

/-- The i.i.d. product law on the two-sided sample space. -/
noncomputable def l1z_PP (μ : Measure ℝ) : Measure l1z_Om :=
  Measure.infinitePi (fun _ : ℤ => μ.prod (volume : Measure unitInterval))

instance l1z_PP_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (l1z_PP μ) := by
  unfold l1z_PP; infer_instance

/-- Paths with no clearing demand before some date (a null set). -/
def l1z_B (z : ℝ) : Set l1z_Om := {ω | ∃ s : ℤ, ∀ j < s, (ω j).1 < z}

/-- Demands: the first coordinates, replaced by `z` on the null set `l1z_B z`. -/
noncomputable def l1z_D (z : ℝ) (ω : l1z_Om) (t : ℤ) : ℝ := by
  classical exact if ω ∈ l1z_B z then z else (ω t).1

lemma l1z_D_B {z : ℝ} {ω : l1z_Om} (hB : ω ∈ l1z_B z) (t : ℤ) : l1z_D z ω t = z := by
  unfold l1z_D; rw [if_pos hB]

lemma l1z_D_nB {z : ℝ} {ω : l1z_Om} (hB : ω ∉ l1z_B z) (t : ℤ) : l1z_D z ω t = (ω t).1 := by
  unfold l1z_D; rw [if_neg hB]

lemma l1z_B_iff (z : ℝ) (ω : l1z_Om) (t : ℤ) :
    ω ∈ l1z_B z ↔ ∃ n : ℕ, ∀ i : ℕ, (ω (t - 1 - n - i)).1 < z := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨(t - s).toNat, fun i => hs _ ?_⟩
    have := Int.self_le_toNat (t - s)
    omega
  · rintro ⟨n, hn⟩
    refine ⟨t - n, fun j hj => ?_⟩
    have := hn (t - 1 - n - j).toNat
    rwa [Int.toNat_of_nonneg (by omega), show t - 1 - (n : ℤ) - (t - 1 - n - j) = j by ring]
      at this

lemma l1z_ex (z : ℝ) (ω : l1z_Om) (t : ℤ) : ∃ k : ℕ, z ≤ l1z_D z ω (t - 1 - k) := by
  by_cases hB : ω ∈ l1z_B z
  · exact ⟨0, by rw [l1z_D_B hB]⟩
  · have : ∃ j < t, z ≤ (ω j).1 := by
      by_contra hcon
      push Not at hcon
      exact hB ⟨t, hcon⟩
    obtain ⟨j, hj, hzj⟩ := this
    refine ⟨(t - 1 - j).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), show t - 1 - (t - 1 - j) = j by ring, l1z_D_nB hB]
    exact hzj

/-- Number of periods since the last clearing demand before `t`: the last clearing demand
before `t` is on date `t - 1 - l1z_k z ω t`. -/
noncomputable def l1z_k (z : ℝ) (ω : l1z_Om) (t : ℤ) : ℕ :=
  sInf {k : ℕ | z ≤ l1z_D z ω (t - 1 - k)}

lemma l1z_k_eq_iff (z : ℝ) (ω : l1z_Om) (t : ℤ) (j : ℕ) :
    l1z_k z ω t = j ↔ z ≤ l1z_D z ω (t - 1 - j) ∧ ∀ i < j, l1z_D z ω (t - 1 - i) < z := by
  have hne : {k : ℕ | z ≤ l1z_D z ω (t - 1 - k)}.Nonempty := l1z_ex z ω t
  constructor
  · rintro rfl
    exact ⟨Nat.sInf_mem hne, fun i hi => not_le.1 (Nat.notMem_of_lt_sInf hi)⟩
  · rintro ⟨h1, h2⟩
    apply le_antisymm (Nat.sInf_le h1)
    by_contra hlt
    push Not at hlt
    exact absurd (Nat.sInf_mem hne) (not_le.2 (h2 _ hlt))

lemma l1z_k_succ_clear {z : ℝ} {ω : l1z_Om} {t : ℤ} (hc : z ≤ l1z_D z ω t) :
    l1z_k z ω (t + 1) = 0 := by
  rw [l1z_k_eq_iff]
  exact ⟨by simpa using hc, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

lemma l1z_k_succ_noclear {z : ℝ} {ω : l1z_Om} {t : ℤ} (hc : l1z_D z ω t < z) :
    l1z_k z ω (t + 1) = l1z_k z ω t + 1 := by
  rw [l1z_k_eq_iff]
  have hs := (l1z_k_eq_iff z ω t (l1z_k z ω t)).1 rfl
  refine ⟨?_, fun i hi => ?_⟩
  · rw [show t + 1 - 1 - ((l1z_k z ω t + 1 : ℕ) : ℤ) = t - 1 - (l1z_k z ω t : ℤ) by
      push_cast; ring]
    exact hs.1
  · rcases i with _ | i
    · simpa using hc
    · rw [show t + 1 - 1 - ((i + 1 : ℕ) : ℤ) = t - 1 - (i : ℤ) by push_cast; ring]
      exact hs.2 i (by omega)

/-- The canonical sequence of a cycle that starts on date `s`. -/
noncomputable def l1z_seq (z : ℝ) (ω : l1z_Om) (s : ℤ) : ℕ → ℝ × unitInterval :=
  fun i => (l1z_D z ω (s + i), (ω (s + i)).2)

/-- Target of the restarted policy on date `t`. -/
noncomputable def l1z_y (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (z : ℝ) (ω : l1z_Om)
    (t : ℤ) : ℝ :=
  l1_target f (l1z_seq z ω (t - l1z_k z ω t)) (l1z_k z ω t)

/-- Pre-order stock of the restarted policy on date `t`. -/
noncomputable def l1z_x (m : ℕ) (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (z : ℝ)
    (ω : l1z_Om) (t : ℤ) : ℕ → ℝ :=
  preInv m (fun i => (l1z_seq z ω (t - l1z_k z ω t) i).1)
    (l1_target f (l1z_seq z ω (t - l1z_k z ω t))) (l1z_k z ω t)

lemma l1z_D_eq_seq (z : ℝ) (ω : l1z_Om) (t : ℤ) :
    l1z_D z ω t = (l1z_seq z ω (t - l1z_k z ω t) (l1z_k z ω t)).1 := by
  simp only [l1z_seq, sub_add_cancel]

/-- The FIFO dynamics hold on every path. -/
lemma l1z_dyn (m : ℕ) (hm : 1 ≤ m) (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (z : ℝ)
    (hz : 0 ≤ z) (hfz : ∀ k a u, f k a u ≤ z) (ω : l1z_Om) (t : ℤ) :
    l1z_x m f z ω (t + 1) =
      ageStock m (postOrder m (l1z_x m f z ω t) (l1z_y f z ω t)) (l1z_D z ω t) := by
  have hR : ageStock m (postOrder m (l1z_x m f z ω t) (l1z_y f z ω t)) (l1z_D z ω t) =
      preInv m (fun i => (l1z_seq z ω (t - l1z_k z ω t) i).1)
        (l1_target f (l1z_seq z ω (t - l1z_k z ω t))) (l1z_k z ω t + 1) := by
    rw [l1z_D_eq_seq z ω t]; rfl
  rw [hR]
  by_cases hc : z ≤ l1z_D z ω t
  · have hk1 : l1z_k z ω (t + 1) = 0 := l1z_k_succ_clear hc
    have h0 : l1z_x m f z ω (t + 1) = fun _ => 0 := by
      unfold l1z_x; rw [hk1]; rfl
    rw [h0]
    refine (l1_reset m _ _ _ ?_).symm
    have hb := (l1_stock_bounds m hm (fun i => (l1z_seq z ω (t - l1z_k z ω t) i).1)
      (l1_target f (l1z_seq z ω (t - l1z_k z ω t))) z hz (fun i => hfz _ _ _)
      (l1z_k z ω t)).2
    rw [l1z_D_eq_seq z ω t] at hc
    linarith
  · push Not at hc
    have hk1 : l1z_k z ω (t + 1) = l1z_k z ω t + 1 := l1z_k_succ_noclear hc
    unfold l1z_x
    rw [hk1, show t + 1 - ((l1z_k z ω t + 1 : ℕ) : ℤ) = t - l1z_k z ω t by push_cast; ring]

/-! ## Shift equivariance -/

/-- Time shift by `k` periods. -/
def l1z_sh (k : ℤ) (ω : l1z_Om) : l1z_Om := fun j => ω (j + k)

lemma l1z_B_sh (z : ℝ) (k : ℤ) (ω : l1z_Om) : l1z_sh k ω ∈ l1z_B z ↔ ω ∈ l1z_B z := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s + k, fun j hj => ?_⟩
    have := hs (j - k) (by omega)
    simpa [l1z_sh] using this
  · rintro ⟨s, hs⟩
    exact ⟨s - k, fun j hj => hs (j + k) (by omega)⟩

lemma l1z_D_sh (z : ℝ) (k : ℤ) (ω : l1z_Om) (t : ℤ) :
    l1z_D z (l1z_sh k ω) t = l1z_D z ω (t + k) := by
  by_cases hB : ω ∈ l1z_B z
  · rw [l1z_D_B ((l1z_B_sh z k ω).2 hB), l1z_D_B hB]
  · rw [l1z_D_nB (fun h => hB ((l1z_B_sh z k ω).1 h)), l1z_D_nB hB]; rfl

lemma l1z_k_sh (z : ℝ) (k : ℤ) (ω : l1z_Om) (t : ℤ) :
    l1z_k z (l1z_sh k ω) t = l1z_k z ω (t + k) := by
  unfold l1z_k
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, l1z_D_sh]
  rw [show t - 1 - (i : ℤ) + k = t + k - 1 - i by ring]

lemma l1z_seq_sh (z : ℝ) (k : ℤ) (ω : l1z_Om) (s : ℤ) :
    l1z_seq z (l1z_sh k ω) s = l1z_seq z ω (s + k) := by
  funext i
  simp only [l1z_seq, l1z_D_sh, l1z_sh]
  rw [show s + (i : ℤ) + k = s + k + i by ring]

lemma l1z_y_sh (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (z : ℝ) (k : ℤ) (ω : l1z_Om)
    (t : ℤ) : l1z_y f z (l1z_sh k ω) t = l1z_y f z ω (t + k) := by
  unfold l1z_y
  rw [l1z_k_sh, l1z_seq_sh,
    show t - (l1z_k z ω (t + k) : ℤ) + k = t + k - l1z_k z ω (t + k) by ring]

lemma l1z_x_sh (m : ℕ) (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (z : ℝ) (k : ℤ)
    (ω : l1z_Om) (t : ℤ) : l1z_x m f z (l1z_sh k ω) t = l1z_x m f z ω (t + k) := by
  unfold l1z_x
  rw [l1z_k_sh, l1z_seq_sh,
    show t - (l1z_k z ω (t + k) : ℤ) + k = t + k - l1z_k z ω (t + k) by ring]

/-! ## The filtration and measurability -/

/-- Information before the order of date `t`: the past dates (reversed) and the uniform draw of
date `t`. -/
noncomputable def l1z_pu (ω : l1z_Om) (t : ℤ) : (ℕ → ℝ × unitInterval) × unitInterval :=
  (fun i : ℕ => ω (t - 1 - i), (ω t).2)

lemma l1z_pu_meas (t : ℤ) : Measurable (fun ω : l1z_Om => l1z_pu ω t) :=
  (measurable_pi_lambda _ (fun _ => measurable_pi_apply _)).prodMk (measurable_pi_apply t).snd

@[instance_reducible]
noncomputable def l1z_F (t : ℤ) : MeasurableSpace l1z_Om :=
  MeasurableSpace.comap (fun ω => l1z_pu ω t) inferInstance

lemma l1z_F_le (t : ℤ) : l1z_F t ≤ (inferInstance : MeasurableSpace l1z_Om) :=
  (l1z_pu_meas t).comap_le

lemma l1z_F_coord {t j : ℤ} (hj : j < t) : Measurable[l1z_F t] (fun ω : l1z_Om => ω j) := by
  have e : (fun ω : l1z_Om => ω j) =
      (fun q : (ℕ → ℝ × unitInterval) × unitInterval => q.1 (t - 1 - j).toNat) ∘
        (fun ω => l1z_pu ω t) := by
    funext ω
    simp only [Function.comp, l1z_pu]
    rw [Int.toNat_of_nonneg (by omega), show t - 1 - (t - 1 - j) = j by ring]
  rw [e]
  exact ((measurable_pi_apply _).comp measurable_fst).comp (comap_measurable _)

lemma l1z_F_u (t : ℤ) : Measurable[l1z_F t] (fun ω : l1z_Om => (ω t).2) := by
  have e : (fun ω : l1z_Om => (ω t).2) = Prod.snd ∘ (fun ω => l1z_pu ω t) := rfl
  rw [e]
  exact measurable_snd.comp (comap_measurable _)

lemma l1z_F_mono : Monotone l1z_F := by
  intro s t hst
  refine Measurable.comap_le ?_
  show Measurable[l1z_F t] (fun ω : l1z_Om => ((fun i : ℕ => ω (s - 1 - i)), (ω s).2))
  refine Measurable.prodMk (l1z_pi_lambda _ (fun i => l1z_F_coord (by omega))) ?_
  rcases lt_or_eq_of_le hst with h | h
  · exact measurable_snd.comp (l1z_F_coord h)
  · subst h; exact l1z_F_u s

noncomputable def l1z_filt : Filtration ℤ (inferInstance : MeasurableSpace l1z_Om) :=
  ⟨l1z_F, l1z_F_mono, l1z_F_le⟩

lemma l1z_B_meas (z : ℝ) (t : ℤ) : MeasurableSet[l1z_F t] (l1z_B z) := by
  have e : l1z_B z = ⋃ n : ℕ, ⋂ i : ℕ, {ω : l1z_Om | (ω (t - 1 - n - i)).1 < z} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
    exact l1z_B_iff z ω t
  rw [e]
  exact MeasurableSet.iUnion (fun n => MeasurableSet.iInter (fun i =>
    measurableSet_lt (l1z_F_coord (by omega)).fst measurable_const))

lemma l1z_D_measF (z : ℝ) {t j : ℤ} (hj : j < t) :
    Measurable[l1z_F t] (fun ω => l1z_D z ω j) := by
  unfold l1z_D
  exact Measurable.ite (l1z_B_meas z t) measurable_const (l1z_F_coord hj).fst

lemma l1z_k_set_meas (z : ℝ) (t : ℤ) (j : ℕ) :
    MeasurableSet[l1z_F t] {ω | l1z_k z ω t = j} := by
  have e : {ω | l1z_k z ω t = j} = {ω | z ≤ l1z_D z ω (t - 1 - j)} ∩
      ⋂ i ∈ Finset.range j, {ω | l1z_D z ω (t - 1 - i) < z} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
    exact l1z_k_eq_iff z ω t j
  rw [e]
  refine (measurableSet_le measurable_const (l1z_D_measF z (by omega))).inter ?_
  exact Finset.measurableSet_biInter _
    (fun i _ => measurableSet_lt (l1z_D_measF z (by omega)) measurable_const)

/-- The canonical sequence of the current cycle, truncated to the information of date `t`. -/
noncomputable def l1z_T (z : ℝ) (ω : l1z_Om) (t : ℤ) (j : ℕ) : ℕ → ℝ × unitInterval :=
  fun i => if i < j then l1z_seq z ω (t - j) i else (0, (ω t).2)

lemma l1z_T_meas (z : ℝ) (t : ℤ) (j : ℕ) : Measurable[l1z_F t] (fun ω => l1z_T z ω t j) := by
  refine l1z_pi_lambda _ (fun i => ?_)
  by_cases hi : i < j
  · simp only [l1z_T, if_pos hi, l1z_seq]
    exact (l1z_D_measF z (by omega)).prodMk (l1z_F_coord (by omega)).snd
  · simp only [l1z_T, if_neg hi]
    exact measurable_const.prodMk (l1z_F_u t)

lemma l1z_y_eq (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (z : ℝ) (ω : l1z_Om) (t : ℤ) :
    l1z_y f z ω t = l1_target f (l1z_T z ω t (l1z_k z ω t)) (l1z_k z ω t) := by
  unfold l1z_y
  apply l1z_target_congr
  · intro i hi; simp [l1z_T, hi]
  · simp [l1z_T, l1z_seq]

lemma l1z_x_eq (m : ℕ) (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (z : ℝ) (ω : l1z_Om)
    (t : ℤ) :
    l1z_x m f z ω t = preInv m (fun i => (l1z_T z ω t (l1z_k z ω t) i).1)
      (l1_target f (l1z_T z ω t (l1z_k z ω t))) (l1z_k z ω t) := by
  unfold l1z_x
  apply l1_preInv_congr
  · intro i hi; simp [l1z_T, hi]
  · intro i hi
    apply l1z_target_congr
    · intro i' hi'; simp [l1z_T, show i' < l1z_k z ω t by omega]
    · simp [l1z_T, hi]

lemma l1z_y_meas (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (hf : ∀ k, Measurable (Function.uncurry (f k))) (z : ℝ) (t : ℤ) :
    Measurable[l1z_F t] (fun ω => l1z_y f z ω t) := by
  have e : (fun ω => l1z_y f z ω t) =
      fun ω => (fun j ω => l1_target f (l1z_T z ω t j) j) (l1z_k z ω t) ω := by
    funext ω; exact l1z_y_eq f z ω t
  rw [e]
  exact l1z_meas_sel _ _ (l1z_k_set_meas z t)
    (fun j => (l1z_target_meas f hf j).comp (l1z_T_meas z t j))

lemma l1z_x_meas (m : ℕ) (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (hf : ∀ k, Measurable (Function.uncurry (f k))) (z : ℝ) (t : ℤ) :
    Measurable[l1z_F t] (fun ω => l1z_x m f z ω t) := by
  have e : (fun ω => l1z_x m f z ω t) =
      fun ω => (fun j ω => preInv m (fun i => (l1z_T z ω t j i).1)
        (l1_target f (l1z_T z ω t j)) j) (l1z_k z ω t) ω := by
    funext ω; exact l1z_x_eq m f z ω t
  rw [e]
  refine l1z_meas_sel (fun ω => l1z_k z ω t) (fun j ω => preInv m (fun i => (l1z_T z ω t j i).1)
    (l1_target f (l1z_T z ω t j)) j) (l1z_k_set_meas z t) (fun j => ?_)
  have h1 : Measurable[l1z_F t] (fun ω : l1z_Om => (((fun i : ℕ => (l1z_T z ω t j i).1) : ℕ → ℝ),
      (l1_target f (l1z_T z ω t j) : ℕ → ℝ))) :=
    (l1z_pi_lambda _ (fun i => ((measurable_pi_apply i).comp
      (l1z_T_meas z t j)).fst)).prodMk ((l1z_targets_meas f hf).comp (l1z_T_meas z t j))
  exact (l1_preInv_seq_meas m j).comp h1

/-! ## Law of the demands, independence, stationarity -/

lemma l1z_B_null (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ)
    (hz1 : μ (Set.Iio z) < 1) : l1z_PP μ (l1z_B z) = 0 := by
  have e : l1z_B z = ⋃ s : ℤ, {ω : l1z_Om | ∀ j < s, (ω j).1 < z} := by
    ext ω; simp [l1z_B]
  rw [e]
  refine measure_iUnion_null (fun s => l1z_null _ _ _ hz1 (fun n => ?_))
  calc l1z_PP μ {ω : l1z_Om | ∀ j < s, (ω j).1 < z}
      ≤ l1z_PP μ {ω : l1z_Om | ∀ j ∈ Finset.Ico (s - n) s, (ω j).1 < z} :=
        measure_mono (fun ω hω j hj => hω j (Finset.mem_Ico.1 hj).2)
    _ = μ (Set.Iio z) ^ n := by
        rw [l1z_PP, l1z_box, Int.card_Ico]
        congr 1
        simp

lemma l1z_ae_nB (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) (hz1 : μ (Set.Iio z) < 1) :
    ∀ᵐ ω ∂(l1z_PP μ), ω ∉ l1z_B z :=
  measure_eq_zero_iff_ae_notMem.1 (l1z_B_null μ z hz1)

lemma l1z_D_ae (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) (hz1 : μ (Set.Iio z) < 1)
    (t : ℤ) : (fun ω : l1z_Om => (ω t).1) =ᵐ[l1z_PP μ] (fun ω => l1z_D z ω t) := by
  filter_upwards [l1z_ae_nB μ z hz1] with ω hω
  rw [l1z_D_nB hω]

lemma l1z_law_fst (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℤ) :
    (l1z_PP μ).map (fun ω : l1z_Om => (ω s).1) = μ := by
  rw [show (fun ω : l1z_Om => (ω s).1) = Prod.fst ∘ (fun ω : l1z_Om => ω s) from rfl,
    ← Measure.map_map measurable_fst (measurable_pi_apply s), l1z_PP,
    Measure.infinitePi_map_eval, Measure.map_fst_prod]
  simp

lemma l1z_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) (hz1 : μ (Set.Iio z) < 1)
    (t : ℤ) : (l1z_PP μ).map (fun ω => l1z_D z ω t) = μ := by
  rw [← Measure.map_congr (l1z_D_ae μ z hz1 t), l1z_law_fst]

lemma l1z_indep (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) (hz1 : μ (Set.Iio z) < 1)
    (t : ℤ) :
    Indep (MeasurableSpace.comap (fun ω => l1z_D z ω t) inferInstance) (l1z_F t) (l1z_PP μ) := by
  have hW : Measurable (fun ω : l1z_Om => fun i : ℕ => ω (t - 1 - i)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have hVW : IndepFun (fun ω : l1z_Om => ω t) (fun ω : l1z_Om => fun i : ℕ => ω (t - 1 - i))
      (l1z_PP μ) := by
    refine l1z_indep_blocks (μ.prod (volume : Measure unitInterval)) {t} (Set.Iio t)
      (by simp) _ _ ?_ ?_
    · exact Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ ({t} : Set ℤ)) =>
        MeasurableSpace.comap (fun ω : l1z_Om => ω i) inferInstance) t rfl)
    · exact l1z_pi_lambda _ (fun i => Measurable.of_comap_le (le_iSup₂ (f := fun j
        (_ : j ∈ Set.Iio t) => MeasurableSpace.comap (fun ω : l1z_Om => ω j) inferInstance)
        (t - 1 - i) (by simp only [Set.mem_Iio]; omega)))
  have hs := l1z_split μ (fun ω : l1z_Om => ω t) (fun ω : l1z_Om => fun i : ℕ => ω (t - 1 - i))
    (measurable_pi_apply t) hW hVW (by rw [l1z_PP, Measure.infinitePi_map_eval])
  exact hs.congr (l1z_D_ae μ z hz1 t) (ae_eq_refl _)

lemma l1z_sh_meas (k : ℤ) : Measurable (l1z_sh k) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

lemma l1z_PP_sh (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℤ) :
    (l1z_PP μ).map (l1z_sh k) = l1z_PP μ :=
  l1z_map_inj (μ.prod (volume : Measure unitInterval)) (fun j : ℤ => j + k)
    (add_left_injective k)

lemma l1z_stat (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ)
    (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (hf : ∀ k, Measurable (Function.uncurry (f k)))
    (z : ℝ) (k : ℤ) :
    (l1z_PP μ).map (fun ω (t : ℤ) =>
        (l1z_x m f z ω (t + k), l1z_y f z ω (t + k), l1z_D z ω (t + k))) =
      (l1z_PP μ).map (fun ω (t : ℤ) => (l1z_x m f z ω t, l1z_y f z ω t, l1z_D z ω t)) := by
  have hΦ : Measurable (fun ω (t : ℤ) => (l1z_x m f z ω t, l1z_y f z ω t, l1z_D z ω t)) :=
    measurable_pi_lambda _ (fun t => ((l1z_x_meas m f hf z t).mono (l1z_F_le t) le_rfl).prodMk
      (((l1z_y_meas f hf z t).mono (l1z_F_le t) le_rfl).prodMk
        ((l1z_D_measF z (lt_add_one t)).mono (l1z_F_le (t + 1)) le_rfl)))
  have e : (fun ω (t : ℤ) =>
        (l1z_x m f z ω (t + k), l1z_y f z ω (t + k), l1z_D z ω (t + k))) =
      (fun ω (t : ℤ) => (l1z_x m f z ω t, l1z_y f z ω t, l1z_D z ω t)) ∘ l1z_sh k := by
    funext ω t
    simp only [Function.comp, l1z_x_sh, l1z_y_sh, l1z_D_sh]
  rw [e, ← Measure.map_map hΦ (l1z_sh_meas k), l1z_PP_sh]

/-! ## The cost identity -/

/-- Dates `0, ..., j - 1` of a canonical sequence have no clearing demand. -/
def l1z_E (z : ℝ) (j : ℕ) : Set (ℕ → ℝ × unitInterval) := {ω' | ∀ i < j, (ω' i).1 < z}

lemma l1z_E_meas (z : ℝ) (j : ℕ) : MeasurableSet (l1z_E z j) := by
  have e : l1z_E z j = ⋂ i ∈ Finset.range j, {ω' : ℕ → ℝ × unitInterval | (ω' i).1 < z} := by
    ext ω'; simp [l1z_E]
  rw [e]
  exact Finset.measurableSet_biInter _
    (fun i _ => measurableSet_lt (measurable_pi_apply i).fst measurable_const)

/-- Canonical cost of date `j` on the event that no earlier date clears. -/
noncomputable def l1z_G (m : ℕ) (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (h p w z : ℝ)
    (j : ℕ) (ω' : ℕ → ℝ × unitInterval) : ℝ≥0∞ :=
  (l1z_E z j).indicator
    (fun ω' => ENNReal.ofReal (periodCost m h p w (fun k => (ω' k).1) (l1_target f ω') j)) ω'

lemma l1z_G_meas (m : ℕ) (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (hf : ∀ k, Measurable (Function.uncurry (f k))) (h p w z : ℝ) (j : ℕ) :
    Measurable (l1z_G m f h p w z j) := by
  have h1 := (measurable_pi_lambda (fun ω' : ℕ → ℝ × unitInterval => fun k => (ω' k).1)
    (fun k => (measurable_pi_apply k).fst)).prodMk (l1z_targets_meas f hf)
  have h2 := (l1_periodCost_seq_meas m h p w j).comp h1
  have h3 := Measurable.indicator h2.ennreal_ofReal (l1z_E_meas z j)
  exact h3

/-- The dates `s, s + 1, ...` as a one-sided sequence. -/
def l1z_bl (s : ℤ) (ω : l1z_Om) : ℕ → ℝ × unitInterval := fun i => ω (s + i)

lemma l1z_bl_meas (s : ℤ) : Measurable (l1z_bl s) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

lemma l1z_map_bl (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℤ) :
    (l1z_PP μ).map (l1z_bl s) = l1_P μ :=
  l1z_map_inj (μ.prod (volume : Measure unitInterval)) (fun i : ℕ => s + (i : ℤ))
    (fun a b hab => by simpa using hab)

/-- Contribution to the cost of date `0` of a cycle that starts on date `-j`. -/
noncomputable def l1z_Fj (m : ℕ) (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (h p w z : ℝ)
    (j : ℕ) (ω : l1z_Om) : ℝ≥0∞ :=
  (Set.Ici z).indicator (1 : ℝ → ℝ≥0∞) ((ω (0 - 1 - (j : ℤ))).1) *
    l1z_G m f h p w z j (l1z_bl (0 - (j : ℤ)) ω)

lemma l1z_Fj_meas (m : ℕ) (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (hf : ∀ k, Measurable (Function.uncurry (f k))) (h p w z : ℝ) (j : ℕ) :
    Measurable (l1z_Fj m f h p w z j) :=
  ((measurable_one.indicator measurableSet_Ici).comp (measurable_pi_apply _).fst).mul
    ((l1z_G_meas m f hf h p w z j).comp (l1z_bl_meas _))

lemma l1z_k0_iff (z : ℝ) (ω : l1z_Om) (hB : ω ∉ l1z_B z) (j : ℕ) :
    l1z_k z ω 0 = j ↔ z ≤ (ω (0 - 1 - (j : ℤ))).1 ∧ l1z_bl (0 - (j : ℤ)) ω ∈ l1z_E z j := by
  rw [l1z_k_eq_iff]
  simp only [l1z_D_nB hB]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    have := h2 (j - 1 - i) (by omega)
    simp only [l1z_bl]
    rwa [show (0 : ℤ) - 1 - ((j - 1 - i : ℕ) : ℤ) = 0 - j + i by omega] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    have := h2 (j - 1 - i) (by omega)
    simp only [l1z_bl] at this
    rwa [show (0 : ℤ) - j + ((j - 1 - i : ℕ) : ℤ) = 0 - 1 - i by omega] at this

/-- Off the null set, the cost of date `0` is the sum over the possible cycle starts. -/
lemma l1z_c0 (m : ℕ) (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (h p w z : ℝ) (ω : l1z_Om)
    (hB : ω ∉ l1z_B z) :
    ENNReal.ofReal (periodCost m h p w (fun i => (l1z_seq z ω (0 - l1z_k z ω 0) i).1)
      (l1_target f (l1z_seq z ω (0 - l1z_k z ω 0))) (l1z_k z ω 0)) =
    ∑' j : ℕ, l1z_Fj m f h p w z j ω := by
  have hseq : ∀ s, l1z_seq z ω s = l1z_bl s ω := fun s => by
    funext i; simp only [l1z_seq, l1z_bl, l1z_D_nB hB]
  obtain ⟨h1, h2⟩ := (l1z_k0_iff z ω hB (l1z_k z ω 0)).1 rfl
  rw [tsum_eq_single (l1z_k z ω 0)]
  · simp only [l1z_Fj, l1z_G]
    rw [Set.indicator_of_mem (show (ω (0 - 1 - (l1z_k z ω 0 : ℤ))).1 ∈ Set.Ici z from h1),
      Set.indicator_of_mem h2, Pi.one_apply, one_mul, hseq]
  · intro j hj
    simp only [l1z_Fj]
    by_cases hc : z ≤ (ω (0 - 1 - (j : ℤ))).1
    · have hE : l1z_bl (0 - (j : ℤ)) ω ∉ l1z_E z j :=
        fun hE => hj ((l1z_k0_iff z ω hB j).2 ⟨hc, hE⟩).symm
      rw [l1z_G, Set.indicator_of_notMem hE, mul_zero]
    · rw [Set.indicator_of_notMem (show (ω (0 - 1 - (j : ℤ))).1 ∉ Set.Ici z from hc),
        zero_mul]

/-- Each start contributes `α` times the canonical cost of its date. -/
lemma l1z_int_Fj (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ)
    (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (hf : ∀ k, Measurable (Function.uncurry (f k)))
    (h p w z : ℝ) (j : ℕ) :
    ∫⁻ ω, l1z_Fj m f h p w z j ω ∂(l1z_PP μ) =
      μ (Set.Ici z) * ∫⁻ ω', l1z_G m f h p w z j ω' ∂(l1_P μ) := by
  have hV : Measurable (fun ω : l1z_Om => (ω (0 - 1 - (j : ℤ))).1) :=
    (measurable_pi_apply _).fst
  have hW : Measurable (l1z_bl (0 - (j : ℤ))) := l1z_bl_meas _
  have hVW0 : IndepFun (fun ω : l1z_Om => ω (0 - 1 - (j : ℤ))) (l1z_bl (0 - (j : ℤ)))
      (l1z_PP μ) := by
    refine l1z_indep_blocks (μ.prod (volume : Measure unitInterval)) {0 - 1 - (j : ℤ)}
      (Set.Ici (0 - (j : ℤ)))
      (Set.disjoint_singleton_left.2 (by simp only [Set.mem_Ici, not_le]; omega)) _ _ ?_ ?_
    · exact Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ ({0 - 1 - (j : ℤ)} : Set ℤ)) =>
        MeasurableSpace.comap (fun ω : l1z_Om => ω i) inferInstance) _ rfl)
    · exact l1z_pi_lambda _ (fun i => Measurable.of_comap_le (le_iSup₂ (f := fun k
        (_ : k ∈ Set.Ici (0 - (j : ℤ))) => MeasurableSpace.comap (fun ω : l1z_Om => ω k)
          inferInstance) (0 - j + i) (by simp only [Set.mem_Ici]; omega)))
  have hVW : IndepFun (fun ω : l1z_Om => (ω (0 - 1 - (j : ℤ))).1) (l1z_bl (0 - (j : ℤ)))
      (l1z_PP μ) := hVW0.comp measurable_fst measurable_id
  have hφ : Measurable ((Set.Ici z).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Ici
  have hψ := l1z_G_meas m f hf h p w z j
  have key := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hφ.comp hV) (hψ.comp hW)
    (hVW.comp hφ hψ)
  have e : ∫⁻ ω, l1z_Fj m f h p w z j ω ∂(l1z_PP μ) =
      ∫⁻ ω, (((Set.Ici z).indicator (1 : ℝ → ℝ≥0∞) ∘
        fun ω : l1z_Om => (ω (0 - 1 - (j : ℤ))).1) *
          (l1z_G m f h p w z j ∘ l1z_bl (0 - (j : ℤ)))) ω ∂(l1z_PP μ) := rfl
  rw [e, key]
  congr 1
  · rw [show ∫⁻ ω, ((Set.Ici z).indicator (1 : ℝ → ℝ≥0∞) ∘
        fun ω : l1z_Om => (ω (0 - 1 - (j : ℤ))).1) ω ∂(l1z_PP μ) =
        ∫⁻ ω, (Set.Ici z).indicator (1 : ℝ → ℝ≥0∞) ((ω (0 - 1 - (j : ℤ))).1) ∂(l1z_PP μ)
        from rfl, ← lintegral_map hφ hV, l1z_law_fst, lintegral_indicator_one measurableSet_Ici]
  · rw [show ∫⁻ ω, (l1z_G m f h p w z j ∘ l1z_bl (0 - (j : ℤ))) ω ∂(l1z_PP μ) =
        ∫⁻ ω, l1z_G m f h p w z j (l1z_bl (0 - (j : ℤ)) ω) ∂(l1z_PP μ) from rfl,
      ← lintegral_map hψ hW, l1z_map_bl]

/-- When some date clears, the canonical cycle cost is the sum of the `l1z_G` terms. -/
lemma l1z_sumG (m : ℕ) (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (h p w z : ℝ)
    (ω' : ℕ → ℝ × unitInterval) (hω' : ∃ j, z ≤ (ω' j).1) :
    ∑' j, l1z_G m f h p w z j ω' =
      ∑ t ∈ Finset.range (clearingLength (fun k => (ω' k).1) z 0),
        ENNReal.ofReal (periodCost m h p w (fun k => (ω' k).1) (l1_target f ω') t) := by
  rw [tsum_eq_sum (s := Finset.range (clearingLength (fun k => (ω' k).1) z 0)) ?_]
  · refine Finset.sum_congr rfl (fun t ht => ?_)
    have hE : ω' ∈ l1z_E z t :=
      ((l1_lt_CL_iff (fun k => (ω' k).1) z t).1 (Finset.mem_range.1 ht)).2
    simp only [l1z_G]
    rw [Set.indicator_of_mem hE]
  · intro t ht
    simp only [l1z_G]
    apply Set.indicator_of_notMem
    intro hE
    exact ht (Finset.mem_range.2 ((l1_lt_CL_iff (fun k => (ω' k).1) z t).2 ⟨hω', hE⟩))

lemma l1z_ae_clear (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) (hz1 : μ (Set.Iio z) < 1) :
    ∀ᵐ ω' ∂(l1_P μ), ∃ j, z ≤ (ω' j).1 := by
  rw [ae_iff]
  refine l1z_null _ _ _ hz1 (fun n => ?_)
  calc l1_P μ {ω' | ¬∃ j, z ≤ (ω' j).1}
      ≤ l1_P μ {ω' : ℕ → ℝ × unitInterval | ∀ j ∈ Finset.range n, (ω' j).1 < z} :=
        measure_mono (fun ω' hω' j _ => not_le.1 (fun hj => hω' ⟨j, hj⟩))
    _ = μ (Set.Iio z) ^ n := by rw [l1_P, l1z_box, Finset.card_range]

/-- `E c_0 = α · l1_cyc`. -/
lemma l1z_cost (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ)
    (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (hf : ∀ k, Measurable (Function.uncurry (f k)))
    (h p w z : ℝ) (hz1 : μ (Set.Iio z) < 1) :
    ∫⁻ ω, ENNReal.ofReal (periodCost m h p w (fun i => (l1z_seq z ω (0 - l1z_k z ω 0) i).1)
      (l1_target f (l1z_seq z ω (0 - l1z_k z ω 0))) (l1z_k z ω 0)) ∂(l1z_PP μ) =
      μ (Set.Ici z) * l1_cyc μ m h p w z f := by
  rw [lintegral_congr_ae ((l1z_ae_nB μ z hz1).mono (fun ω hω => l1z_c0 m f h p w z ω hω)),
    lintegral_tsum (fun j => (l1z_Fj_meas m f hf h p w z j).aemeasurable)]
  simp_rw [l1z_int_Fj μ m f hf h p w z]
  rw [ENNReal.tsum_mul_left,
    ← lintegral_tsum (fun j => (l1z_G_meas m f hf h p w z j).aemeasurable)]
  congr 1
  unfold l1_cyc
  exact lintegral_congr_ae ((l1z_ae_clear μ z hz1).mono
    (fun ω' hω' => l1z_sumG m f h p w z ω' hω'))

/-! ## Assembly -/

/-- The cost of date `t` of the restarted policy is the canonical cost of its cycle date. -/
lemma l1z_cost_eq (m : ℕ) (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (z h p w : ℝ)
    (ω : l1z_Om) (t : ℤ) :
    h * max 0 (∑ k ∈ Finset.range m, postOrder m (l1z_x m f z ω t) (l1z_y f z ω t) k -
        l1z_D z ω t) +
      p * max 0 (l1z_D z ω t -
        ∑ k ∈ Finset.range m, postOrder m (l1z_x m f z ω t) (l1z_y f z ω t) k) +
      w * leftover (postOrder m (l1z_x m f z ω t) (l1z_y f z ω t)) (l1z_D z ω t) 0 =
    periodCost m h p w (fun i => (l1z_seq z ω (t - l1z_k z ω t) i).1)
      (l1_target f (l1z_seq z ω (t - l1z_k z ω t))) (l1z_k z ω t) := by
  rw [l1z_D_eq_seq z ω t]; rfl

/-- The restarted policy as a stationary policy. -/
noncomputable def l1z_pol (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m)
    (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (hf : ∀ k, Measurable (Function.uncurry (f k)))
    (z : ℝ) (hz : 0 ≤ z) (hfz : ∀ k a u, f k a u ≤ z) (hz1 : μ (Set.Iio z) < 1) :
    StationaryPolicy μ m where
  Ω := l1z_Om
  P := l1z_PP μ
  𝓕 := l1z_filt
  D := fun t ω => l1z_D z ω t
  x := fun t ω => l1z_x m f z ω t
  y := fun t ω => l1z_y f z ω t
  meas_D := fun t => l1z_D_measF z (lt_add_one t)
  law := fun t => l1z_law μ z hz1 t
  indep := fun t => l1z_indep μ z hz1 t
  meas_x := fun t => l1z_x_meas m f hf z t
  meas_y := fun t => l1z_y_meas f hf z t
  dyn := fun t ω => l1z_dyn m hm f z hz hfz ω t
  stationary := fun k => l1z_stat μ m f hf z k

/-- (Z) Restarting a canonical cycle policy after every clearing demand on a two-sided demand
sequence gives a stationary policy whose cost per period is `α` times the expected cycle cost. -/
theorem l1_stationary (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (A : Set ℝ) (hAz : A ⊆ Set.Icc 0 (nvTarget μ h p))
    (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (hf : ∀ k, Measurable (Function.uncurry (f k)))
    (hfA : ∀ k a u, f k a u ∈ A) :
    ∃ π' : StationaryPolicy μ m,
      (∀ t ω, π'.y t ω ∈ A ∧ 0 ≤ π'.stock t ω ∧ π'.stock t ω ≤ nvTarget μ h p) ∧
      ∫⁻ ω, ENNReal.ofReal (h * max 0 (π'.stock 0 ω - π'.D 0 ω) +
          p * max 0 (π'.D 0 ω - π'.stock 0 ω) + w * π'.expiryAt 0 ω) ∂π'.P =
        μ (Set.Ici (nvTarget μ h p)) * l1_cyc μ m h p w (nvTarget μ h p) f := by
  have hz1 : μ (Set.Iio (nvTarget μ h p)) < 1 := l1z_Iio_lt_one μ hμ h p hh hp
  have hfz : ∀ k a u, f k a u ≤ nvTarget μ h p := fun k a u => (hAz (hfA k a u)).2
  refine ⟨l1z_pol μ m hm f hf (nvTarget μ h p) hz.le hfz hz1, fun t ω => ⟨hfA _ _ _, ?_, ?_⟩, ?_⟩
  · exact l1_stock_nonneg m (fun i => (l1z_seq (nvTarget μ h p) ω (t - l1z_k (nvTarget μ h p) ω t) i).1)
      (l1_target f (l1z_seq (nvTarget μ h p) ω (t - l1z_k (nvTarget μ h p) ω t)))
      (l1z_k (nvTarget μ h p) ω t)
  · exact (l1_stock_bounds m hm
      (fun i => (l1z_seq (nvTarget μ h p) ω (t - l1z_k (nvTarget μ h p) ω t) i).1)
      (l1_target f (l1z_seq (nvTarget μ h p) ω (t - l1z_k (nvTarget μ h p) ω t)))
      (nvTarget μ h p) hz.le (fun i => hfz _ _ _) (l1z_k (nvTarget μ h p) ω t)).2
  · rw [← l1z_cost μ m f hf h p w (nvTarget μ h p) hz1]
    refine lintegral_congr (fun ω => ?_)
    rw [← l1z_cost_eq m f (nvTarget μ h p) h p w ω 0]
    rfl

/-! ## Steps 2 and 3 of the proof of Lemma 1: restart a cycle policy and make it stationary

`l1_canonical` writes the policy in canonical form with the same expected cycle cost, and
`l1_stationary` restarts the canonical policy after every clearing demand on a two-sided demand
sequence, which gives a stationary policy whose cost per period is `α` times the cycle cost. -/

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (A : Set ℝ)
    (hA : MeasurableSet A) (hAz : A ⊆ Set.Icc 0 (nvTarget μ h p)) (S : DemandEnv μ)
    (π : Policy S) (hy : ∀ t ω, π.y t ω ∈ A) :
    ∃ π' : StationaryPolicy μ m,
      (∀ t ω, π'.y t ω ∈ A ∧ 0 ≤ π'.stock t ω ∧ π'.stock t ω ≤ nvTarget μ h p) ∧
      ∫⁻ ω, ENNReal.ofReal (h * max 0 (π'.stock 0 ω - π'.D 0 ω) +
          p * max 0 (π'.D 0 ω - π'.stock 0 ω) + w * π'.expiryAt 0 ω) ∂π'.P =
        μ (Set.Ici (nvTarget μ h p)) *
          ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S.D k ω) (nvTarget μ h p) 0),
            ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P := by
  obtain ⟨f, hf, hfA, hcyc⟩ := l1_canonical μ m h p w (nvTarget μ h p) A hA S π hy
  obtain ⟨π', hπ', hcost⟩ := l1_stationary μ hμ hint m hm h p w hh hp hw hz A hAz f hf hfA
  exact ⟨π', hπ', by rw [hcost, hcyc]⟩
