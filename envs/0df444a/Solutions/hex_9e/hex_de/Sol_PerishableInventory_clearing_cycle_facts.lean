-- Prove2me | solution 1 for PerishableInventory.clearing_cycle_facts
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:49.116216+00:00
-- url     : https://prove2.me/submissions/3d0f069d-a68a-4185-bd76-6708d3b8e6ab

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion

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

/-! ## (a) The clearing probability is at least `h / (p + h)` -/

/-- `μ(D < z*) ≤ p / (p + h)`. -/
lemma l1t_Iio_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) :
    (μ (Set.Iio (nvTarget μ h p))).toReal ≤ p / (p + h) := by
  -- every `y < z*` has `F(y) ≤ p / (p + h)`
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
  -- continuity from below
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

lemma l1t_part_a (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) :
    h / (p + h) ≤ (μ (Set.Ici (nvTarget μ h p))).toReal := by
  have h1 := l1t_Iio_le μ hμ h p hh hp
  have h2 : μ (Set.Iio (nvTarget μ h p)) + μ (Set.Ici (nvTarget μ h p)) = 1 := by
    have hdisj : Disjoint (Set.Iio (nvTarget μ h p)) (Set.Ici (nvTarget μ h p)) :=
      Set.disjoint_left.2 (fun x hx hx' => not_le.2 (Set.mem_Iio.1 hx) (Set.mem_Ici.1 hx'))
    rw [← measure_union hdisj measurableSet_Ici, Set.Iio_union_Ici, measure_univ]
  have h3 : (μ (Set.Iio (nvTarget μ h p))).toReal + (μ (Set.Ici (nvTarget μ h p))).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h2, ENNReal.toReal_one]
  have hph : 0 < p + h := by linarith
  have h4 : h / (p + h) + p / (p + h) = 1 := by
    rw [← add_div, add_comm h p, div_self hph.ne']
  linarith

/-! ## (c) The packing splits at a clearing demand -/

lemma l1t_packing_mono (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) :
    ∀ a b, a ≤ b → packing m a d y ≤ packing m b d y := by
  have pr := packing_recursion m hm d
  have step : ∀ n, packing m n d y ≤ packing m (n + 1) d y := by
    intro n
    rcases lt_or_ge (n + 1) m with h1 | h1
    · rw [pr.1 y n (by omega), pr.1 y (n + 1) h1]
    · rw [pr.2.1 y (n + 1) h1, Nat.add_sub_cancel]
      exact le_max_left _ _
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact ih.trans (step b)

lemma l1t_max_add (a b c e : ℝ) : max (a + b) (a + c + e) = a + max b (c + e) := by
  rw [add_assoc, max_add_add_left]

lemma l1t_packing_split (m : ℕ) (hm : 1 ≤ m) (z : ℝ) (d y : ℕ → ℝ) (j : ℕ)
    (hd : ∀ i, 0 ≤ d i) (hy : ∀ i, y i ≤ z) (hj : z ≤ d j) :
    ∀ r, packing m (j + 1 + r) d y = packing m (j + 1) d y +
      packing m r (fun i => d (j + 1 + i)) (fun i => y (j + 1 + i)) := by
  have pr := packing_recursion m hm d
  have pr' := packing_recursion m hm (fun i => d (j + 1 + i))
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      rw [pr'.1 _ 0 (by omega), add_zero, add_zero]
    · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rcases lt_or_ge (j + 1 + (r + 1)) m with hn | hn
      · rw [pr.1 y _ hn, pr.1 y (j + 1) (by omega), pr'.1 _ (r + 1) (by omega), add_zero]
      · rw [pr.2.1 y _ hn]
        have e1 : j + 1 + (r + 1) - 1 = j + 1 + r := by omega
        rw [e1, ih r (by omega)]
        rcases le_or_gt m (r + 1) with hr1 | hr1
        · -- the last window lies after the clearing date
          have e2 : j + 1 + (r + 1) - m = j + 1 + (r + 1 - m) := by omega
          rw [e2, ih (r + 1 - m) (by omega), pr'.2.1 _ (r + 1) hr1]
          have e3 : r + 1 - 1 = r := by omega
          rw [e3]
          have hws : windowSurplus m d y (j + 1 + (r + 1 - m)) =
              windowSurplus m (fun i => d (j + 1 + i)) (fun i => y (j + 1 + i)) (r + 1 - m) := by
            unfold windowSurplus
            congr 1
            refine Finset.sum_congr rfl (fun k _ => ?_)
            show d (j + 1 + (r + 1 - m) + k) = d (j + 1 + (r + 1 - m + k))
            congr 1
            omega
          rw [hws]
          exact l1t_max_add _ _ _ _
        · -- the last window contains the clearing date, so its surplus is at most 0
          have hws : windowSurplus m d y (j + 1 + (r + 1) - m) ≤ 0 := by
            unfold windowSurplus
            have hsum : d j ≤ ∑ k ∈ Finset.range m, d (j + 1 + (r + 1) - m + k) := by
              have hmem : j - (j + 1 + (r + 1) - m) ∈ Finset.range m :=
                Finset.mem_range.2 (by omega)
              have h1 := Finset.single_le_sum (f := fun k => d (j + 1 + (r + 1) - m + k))
                (fun k _ => hd _) hmem
              have e : j + 1 + (r + 1) - m + (j - (j + 1 + (r + 1) - m)) = j := by omega
              calc d j = d (j + 1 + (r + 1) - m + (j - (j + 1 + (r + 1) - m))) := by rw [e]
                _ ≤ _ := h1
            linarith [hy (j + 1 + (r + 1) - m)]
          have hP : packing m (j + 1 + r) d y = packing m (j + 1) d y := by
            rw [ih r (by omega), pr'.1 _ r (by omega), add_zero]
          have hmono := l1t_packing_mono m hm d y (j + 1 + (r + 1) - m) (j + 1 + r) (by omega)
          rw [hP] at hmono
          rw [pr'.1 _ (r + 1) hr1, pr'.1 _ r (by omega)]
          simp only [add_zero]
          apply max_eq_left
          linarith

/-! ## (d) to (f): clearing events -/

/-- No clearing among the `t` demands from `pos` on. -/
def l1t_B {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (pos t : ℕ) : Set S.Ω :=
  {ω | ∀ i < t, S.D (pos + i) ω < z}

lemma l1t_B_meas {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (pos t : ℕ) :
    MeasurableSet[S.𝓕 (pos + t)] (l1t_B S z pos t) := by
  have e : l1t_B S z pos t = ⋂ i ∈ Finset.range t, S.D (pos + i) ⁻¹' Set.Iio z := by
    ext ω; simp [l1t_B]
  rw [e]
  refine Finset.measurableSet_biInter _ (fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  have hD : Measurable[S.𝓕 (pos + t)] (S.D (pos + i)) :=
    (S.meas (pos + i)).mono (S.𝓕.mono (by omega)) le_rfl
  exact hD measurableSet_Iio

lemma l1t_D_prob {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) (s : Set ℝ) (hs : MeasurableSet s) :
    S.P (S.D t ⁻¹' s) = μ s := by
  rw [← Measure.map_apply (l1_D_meas S t) hs, S.law t]

lemma l1t_B_prob {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (z : ℝ) (pos : ℕ) :
    ∀ t, S.P (l1t_B S z pos t) = (1 - μ (Set.Ici z)) ^ t := by
  intro t
  induction t with
  | zero =>
    have e : l1t_B S z pos 0 = Set.univ := by ext ω; simp [l1t_B]
    rw [e, measure_univ, pow_zero]
  | succ t ih =>
    have hsplit : l1t_B S z pos (t + 1) = l1t_B S z pos t ∩ (S.D (pos + t) ⁻¹' Set.Iio z) := by
      ext ω
      simp only [l1t_B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio]
      constructor
      · intro hω
        exact ⟨fun i hi => hω i (by omega), hω t (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · exact h1 i hi
        · subst hi; exact h2
    have hind := (Indep_iff _ _ _).1 (S.indep (pos + t)) (S.D (pos + t) ⁻¹' Set.Iio z)
      (l1t_B S z pos t) ⟨Set.Iio z, measurableSet_Iio, rfl⟩ (l1t_B_meas S z pos t)
    have hlaw : S.P (S.D (pos + t) ⁻¹' Set.Iio z) = 1 - μ (Set.Ici z) := by
      rw [l1t_D_prob S _ _ measurableSet_Iio, ← Set.compl_Ici,
        prob_compl_eq_one_sub measurableSet_Ici]
    rw [hsplit, Set.inter_comm, hind, hlaw, ih]
    ring

lemma l1t_CL_eq_iff (ξ : ℕ → ℝ) (z : ℝ) (pos k : ℕ) (hk : 1 ≤ k) :
    clearingLength ξ z pos = k ↔ (∀ i < k - 1, ξ (pos + i) < z) ∧ z ≤ ξ (pos + (k - 1)) := by
  rw [← l1_CL_shift]
  have h1 := l1_lt_CL_iff (fun i => ξ (pos + i)) z (k - 1)
  have h2 := l1_lt_CL_iff (fun i => ξ (pos + i)) z k
  beta_reduce at h1 h2
  constructor
  · intro hN
    have a1 : k - 1 < clearingLength (fun i => ξ (pos + i)) z 0 := by omega
    have a2 : ¬ k < clearingLength (fun i => ξ (pos + i)) z 0 := by omega
    obtain ⟨⟨j, hj⟩, hlt⟩ := h1.1 a1
    refine ⟨hlt, ?_⟩
    by_contra hc
    push Not at hc
    apply a2
    refine h2.2 ⟨⟨j, hj⟩, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (k - 1) with hi' | hi'
    · exact hlt i hi'
    · have e : i = k - 1 := by omega
      rw [e]; exact hc
  · rintro ⟨hlt, hge⟩
    have a1 : k - 1 < clearingLength (fun i => ξ (pos + i)) z 0 := h1.2 ⟨⟨k - 1, hge⟩, hlt⟩
    have a2 : ¬ k < clearingLength (fun i => ξ (pos + i)) z 0 := by
      intro hc
      obtain ⟨-, hlt'⟩ := h2.1 hc
      have := hlt' (k - 1) (by omega)
      linarith
    omega

lemma l1t_lt_CL_iff' (ξ : ℕ → ℝ) (z : ℝ) (pos t : ℕ) :
    t < clearingLength ξ z pos ↔ (∃ j, z ≤ ξ (pos + j)) ∧ ∀ i < t, ξ (pos + i) < z := by
  rw [← l1_CL_shift]
  exact l1_lt_CL_iff (fun i => ξ (pos + i)) z t

lemma l1t_part_d {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (z : ℝ)
    (pos k : ℕ) (hk : 1 ≤ k) :
    S.P {ω | clearingLength (fun i => S.D i ω) z pos = k} =
      (1 - μ (Set.Ici z)) ^ (k - 1) * μ (Set.Ici z) := by
  have hset : {ω | clearingLength (fun i => S.D i ω) z pos = k} =
      l1t_B S z pos (k - 1) ∩ (S.D (pos + (k - 1)) ⁻¹' Set.Ici z) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, l1t_B]
    exact l1t_CL_eq_iff (fun i => S.D i ω) z pos k hk
  have hind := (Indep_iff _ _ _).1 (S.indep (pos + (k - 1))) (S.D (pos + (k - 1)) ⁻¹' Set.Ici z)
    (l1t_B S z pos (k - 1)) ⟨Set.Ici z, measurableSet_Ici, rfl⟩ (l1t_B_meas S z pos (k - 1))
  rw [hset, Set.inter_comm, hind, l1t_D_prob S _ _ measurableSet_Ici, l1t_B_prob]
  ring

/-- With `α > 0`, some demand from `pos` on clears almost surely. -/
lemma l1t_never_null {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (z : ℝ)
    (hα : μ (Set.Ici z) ≠ 0) (pos : ℕ) :
    S.P {ω | ∀ j, S.D (pos + j) ω < z} = 0 := by
  have hle : ∀ t, S.P {ω | ∀ j, S.D (pos + j) ω < z} ≤ (1 - μ (Set.Ici z)) ^ t := by
    intro t
    rw [← l1t_B_prob S z pos t]
    exact measure_mono (fun ω hω i _ => hω i)
  have hlt : 1 - μ (Set.Ici z) < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hα
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
  exact le_antisymm (ge_of_tendsto' hlim hle) bot_le

lemma l1t_clear_ae {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (z : ℝ)
    (hα : μ (Set.Ici z) ≠ 0) (pos : ℕ) :
    ∀ᵐ ω ∂S.P, ∃ j, z ≤ S.D (pos + j) ω := by
  rw [ae_iff]
  have e : {ω | ¬ ∃ j, z ≤ S.D (pos + j) ω} = {ω | ∀ j, S.D (pos + j) ω < z} := by
    ext ω; simp
  rw [e]
  exact l1t_never_null S z hα pos

lemma l1t_sum_range_tsum (n : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑ t ∈ Finset.range n, f t = ∑' t, (if t < n then f t else 0) := by
  rw [tsum_eq_sum (s := Finset.range n) (fun t ht => by
    rw [Finset.mem_range] at ht; simp [ht])]
  exact Finset.sum_congr rfl (fun t ht => (if_pos (Finset.mem_range.1 ht)).symm)

/-- On the event that some demand from `pos` on clears, `t < N` iff no clearing in the first
`t` demands. -/
lemma l1t_ite_ae {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (z : ℝ)
    (hα : μ (Set.Ici z) ≠ 0) (pos : ℕ) (F : ℕ → S.Ω → ℝ≥0∞) :
    (fun ω => ∑' t, (if t < clearingLength (fun i => S.D i ω) z pos then F t ω else 0)) =ᵐ[S.P]
      (fun ω => ∑' t, (l1t_B S z pos t).indicator (F t) ω) := by
  filter_upwards [l1t_clear_ae S z hα pos] with ω hω
  congr 1
  funext t
  by_cases hb : ω ∈ l1t_B S z pos t
  · have ht : t < clearingLength (fun i => S.D i ω) z pos :=
      (l1t_lt_CL_iff' _ z pos t).2 ⟨hω, hb⟩
    rw [if_pos ht, Set.indicator_of_mem hb]
  · have ht : ¬ t < clearingLength (fun i => S.D i ω) z pos :=
      fun ht => hb ((l1t_lt_CL_iff' _ z pos t).1 ht).2
    rw [if_neg ht, Set.indicator_of_notMem hb]

lemma l1t_part_e {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (z : ℝ)
    (hα : μ (Set.Ici z) ≠ 0) (pos : ℕ) :
    ∫⁻ ω, (clearingLength (fun i => S.D i ω) z pos : ℝ≥0∞) ∂S.P = (μ (Set.Ici z))⁻¹ := by
  have hpath : ∀ ω, (clearingLength (fun i => S.D i ω) z pos : ℝ≥0∞) =
      ∑' t, (if t < clearingLength (fun i => S.D i ω) z pos then (fun _ _ => (1 : ℝ≥0∞)) t ω
        else 0) := by
    intro ω
    rw [← l1t_sum_range_tsum]
    simp
  rw [lintegral_congr hpath, lintegral_congr_ae (l1t_ite_ae S z hα pos _)]
  have hBm : ∀ t, MeasurableSet (l1t_B S z pos t) := fun t =>
    S.𝓕.le (pos + t) _ (l1t_B_meas S z pos t)
  rw [lintegral_tsum (fun t => (measurable_const.indicator (hBm t)).aemeasurable)]
  have hterm : ∀ t, ∫⁻ ω, (l1t_B S z pos t).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂S.P =
      (1 - μ (Set.Ici z)) ^ t := by
    intro t
    rw [lintegral_indicator_const (hBm t), one_mul, l1t_B_prob]
  simp_rw [hterm]
  rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-! ## (f) The cycle cost of never ordering -/

/-- Holding and lost-sales cost of a period with no stock. -/
noncomputable def l1t_phi (h p x : ℝ) : ℝ := h * max 0 (0 - x) + p * max 0 (x - 0)

lemma l1t_postOrder_zero (m : ℕ) : postOrder m (fun _ => 0) 0 = fun _ => 0 := by
  funext k
  unfold postOrder
  split_ifs <;> simp

lemma l1t_preInv_zero (m : ℕ) (d : ℕ → ℝ) : ∀ t, preInv m d (fun _ => 0) t = fun _ => 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    funext k
    simp only [preInv]
    rw [ih, l1t_postOrder_zero]
    unfold ageStock leftover
    split_ifs
    · exact min_eq_left (le_max_left _ _)
    · rfl

lemma l1t_periodCost_zero (m : ℕ) (h p w : ℝ) (d : ℕ → ℝ) (t : ℕ) :
    periodCost m h p w d (fun _ => 0) t = l1t_phi h p (d t) := by
  have hpost : postInv m d (fun _ => 0) t = fun _ => 0 := by
    simp only [postInv]
    rw [l1t_preInv_zero]
    exact l1t_postOrder_zero m
  unfold periodCost stockAfterOrder expiry
  rw [hpost]
  unfold leftover l1t_phi
  simp only [Finset.sum_const_zero, zero_sub, sub_zero]
  rw [min_eq_left (le_max_left _ _), mul_zero, add_zero]

lemma l1t_int_mis (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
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

lemma l1t_phi_meas (h p : ℝ) : Measurable (fun x => ENNReal.ofReal (l1t_phi h p x)) := by
  unfold l1t_phi
  exact ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.max
    (measurable_const.sub measurable_id))).add (measurable_const.mul (measurable_const.max
    (measurable_id.sub measurable_const))))

lemma l1t_phi_lint {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (S : DemandEnv μ) (t : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (l1t_phi h p (S.D t ω)) ∂S.P = ENNReal.ofReal (mismatch μ h p 0) := by
  rw [← lintegral_map (l1t_phi_meas h p) (l1_D_meas S t), S.law t]
  have hI : Integrable (fun x => l1t_phi h p x) μ := l1t_int_mis μ hint h p 0
  have hnn : 0 ≤ᵐ[μ] (fun x => l1t_phi h p x) := Eventually.of_forall (fun x =>
    add_nonneg (mul_nonneg hh (le_max_left _ _)) (mul_nonneg hp (le_max_left _ _)))
  rw [show mismatch μ h p 0 = ∫ x, l1t_phi h p x ∂μ from rfl,
    ofReal_integral_eq_lintegral_ofReal hI hnn]

lemma l1t_part_f {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable id μ) (m : ℕ)
    (h p w : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (S : DemandEnv μ) (z : ℝ)
    (hα : μ (Set.Ici z) ≠ 0) :
    ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun i => S.D i ω) z 0),
        ENNReal.ofReal (periodCost m h p w (fun i => S.D i ω) (fun _ => 0) t) ∂S.P =
      ENNReal.ofReal (mismatch μ h p 0) / μ (Set.Ici z) := by
  have hpath : ∀ ω, ∑ t ∈ Finset.range (clearingLength (fun i => S.D i ω) z 0),
      ENNReal.ofReal (periodCost m h p w (fun i => S.D i ω) (fun _ => 0) t) =
      ∑' t, (if t < clearingLength (fun i => S.D i ω) z 0 then
        (fun t ω => ENNReal.ofReal (l1t_phi h p (S.D t ω))) t ω else 0) := by
    intro ω
    rw [← l1t_sum_range_tsum]
    simp only [l1t_periodCost_zero]
  rw [lintegral_congr hpath, lintegral_congr_ae (l1t_ite_ae S z hα 0 _)]
  have hBm : ∀ t, MeasurableSet[S.𝓕 t] (l1t_B S z 0 t) := fun t => by
    have := l1t_B_meas S z 0 t
    rwa [zero_add] at this
  have hFm : ∀ t, Measurable[MeasurableSpace.comap (S.D t) inferInstance]
      (fun ω => ENNReal.ofReal (l1t_phi h p (S.D t ω))) := fun t =>
    (l1t_phi_meas h p).comp (Measurable.of_comap_le le_rfl)
  rw [lintegral_tsum (fun t => (((hFm t).mono (l1_D_meas S t).comap_le le_rfl).indicator
    (S.𝓕.le t _ (hBm t))).aemeasurable)]
  have hterm : ∀ t, ∫⁻ ω, (l1t_B S z 0 t).indicator
      (fun ω => ENNReal.ofReal (l1t_phi h p (S.D t ω))) ω ∂S.P =
      (1 - μ (Set.Ici z)) ^ t * ENNReal.ofReal (mismatch μ h p 0) := by
    intro t
    have e : (l1t_B S z 0 t).indicator (fun ω => ENNReal.ofReal (l1t_phi h p (S.D t ω))) =
        fun ω => (l1t_B S z 0 t).indicator (fun _ => (1 : ℝ≥0∞)) ω *
          ENNReal.ofReal (l1t_phi h p (S.D t ω)) := by
      funext ω
      by_cases hb : ω ∈ l1t_B S z 0 t <;> simp [hb]
    rw [e, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (S.𝓕.le t) (l1_D_meas S t).comap_le (S.indep t).symm
      (measurable_const.indicator (hBm t)) (hFm t),
      lintegral_indicator_const (S.𝓕.le t _ (hBm t)), one_mul, l1t_B_prob,
      l1t_phi_lint hint h p hh hp S t]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one, div_eq_mul_inv, mul_comm]

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (S : DemandEnv μ) :
    h / (p + h) ≤ (μ (Set.Ici (nvTarget μ h p))).toReal ∧
    (∀ (d y : ℕ → ℝ) (t : ℕ), stockAfterOrder m d y t ≤ nvTarget μ h p →
      nvTarget μ h p ≤ d t → ∀ k, preInv m d y (t + 1) k = 0) ∧
    (∀ (d y : ℕ → ℝ) (n j : ℕ), (∀ i, 0 ≤ d i) → (∀ i, y i ≤ nvTarget μ h p) → j < n →
      nvTarget μ h p ≤ d j →
      packing m n d y = packing m (j + 1) d y +
        packing m (n - (j + 1)) (fun i => d (j + 1 + i)) (fun i => y (j + 1 + i))) ∧
    (∀ pos k : ℕ, 1 ≤ k →
      S.P {ω | clearingLength (fun i => S.D i ω) (nvTarget μ h p) pos = k} =
        (1 - μ (Set.Ici (nvTarget μ h p))) ^ (k - 1) * μ (Set.Ici (nvTarget μ h p))) ∧
    (∀ pos : ℕ, ∫⁻ ω, (clearingLength (fun i => S.D i ω) (nvTarget μ h p) pos : ℝ≥0∞) ∂S.P =
      (μ (Set.Ici (nvTarget μ h p)))⁻¹) ∧
    ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun i => S.D i ω) (nvTarget μ h p) 0),
        ENNReal.ofReal (periodCost m h p w (fun i => S.D i ω) (fun _ => 0) t) ∂S.P =
      ENNReal.ofReal (mismatch μ h p 0) / μ (Set.Ici (nvTarget μ h p)) := by
  have ha := l1t_part_a μ hμ h p hh hp
  have hα : μ (Set.Ici (nvTarget μ h p)) ≠ 0 := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at ha
    have : 0 < h / (p + h) := div_pos hh (by linarith)
    linarith
  refine ⟨ha, ?_, ?_, ?_, ?_, ?_⟩
  · intro d y t hst hd k
    rw [l1_reset m d y t (hst.trans hd)]
  · intro d y n j hd hy hjn hj
    obtain ⟨r, rfl⟩ : ∃ r, n = j + 1 + r := ⟨n - (j + 1), by omega⟩
    rw [show j + 1 + r - (j + 1) = r by omega]
    exact l1t_packing_split m hm _ d y j hd hy hj r
  · intro pos k hk
    exact l1t_part_d S _ pos k hk
  · intro pos
    exact l1t_part_e S _ hα pos
  · exact l1t_part_f hint m h p w hh.le hp.le S _ hα
