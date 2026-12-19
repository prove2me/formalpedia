-- Prove2me | solution 1 for ChoresWMMS.chained_window_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:44:33.624962+00:00
-- url     : https://prove2.me/submissions/a09befba-df58-43c6-bf8a-557d8e903d66

import Theorems.hex_b6.hex_ad.Thm_ChoresWMMS_window_social_cost_bound

open ChoresWMMS Finset

theorem solution {n m : ℕ} (I : ChoresWMMS.Instance (Fin n) (Fin m))
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (t : ℕ) (c : ℕ → ℕ) (A : ℕ → Fin n) (hc0 : c 0 = 0)
    (hmono : ∀ i < t, c i ≤ c (i + 1))
    (hact : ∀ i < t, ∀ e ∈ itemInterval (m := m) (c i + 1) (c (i + 1)), A i ∈ activeSet I own e) :
    socialCost I own (c t) univ ≤
      ∑ i ∈ range t, I.cost (A i) (itemInterval (c i + 1) (c (i + 1))) := by
  obtain ⟨hsc, hwin⟩ := window_social_cost_bound I own hrun
  have h0 : socialCost I own 0 univ = 0 := by
    rw [hsc 0]
    apply Finset.sum_eq_zero
    intro e he
    simp at he
  induction t with
  | zero => rw [hc0, h0]; simp
  | succ t ih =>
    have ih' := ih (fun i hi => hmono i (by omega)) (fun i hi => hact i (by omega))
    have hw := hwin (A t) (c t + 1) (c (t + 1)) (by omega) (by have := hmono t (by omega); omega)
      (hact t (by omega))
    rw [Nat.add_sub_cancel] at hw
    rw [Finset.sum_range_succ]
    linarith
