-- Prove2me | solution 1 for ChoresWMMS.heaviest_agent_n_wmms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:17:44.948433+00:00
-- url     : https://prove2.me/submissions/dcbc40f1-0012-442c-a345-71ab6512ca07

import Theorems.hex_bb.hex_e0.Thm_ChoresWMMS_wmms_total_cost_bounds

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (hpos : ∀ j, 0 < I.w j)
    (hnn : ∀ i e, 0 ≤ I.v i e) (h : N) (hmax : ∀ j, I.w j ≤ I.w h) :
    IsApproxWMMS I (Fintype.card N) (fun _ => h) := by
  intro i
  have hS : 0 < ∑ j, I.w j := Finset.sum_pos (fun j _ => hpos j) univ_nonempty
  by_cases hi : i = h
  · subst hi
    have hb : bundle (fun _ : M => i) i = univ := by ext e; simp [bundle]
    rw [hb]
    have hlow := (wmms_total_cost_bounds I hpos i (hnn i)).2
    have hsum : ∑ j, I.w j ≤ (Fintype.card N) * I.w i := by
      calc ∑ j, I.w j ≤ ∑ _j : N, I.w i := Finset.sum_le_sum (fun j _ => hmax j)
        _ = (Fintype.card N) * I.w i := by simp
    have hc : 0 ≤ I.cost i univ := Finset.sum_nonneg (fun e _ => hnn i e)
    rw [div_le_iff₀ hS] at hlow
    -- cost * w_i ≤ cost * (n w_i)/... : from hlow: w_i * cost ≤ WMMS * Σw ≤ WMMS * n w_i
    have hW0 : 0 ≤ WMMS I i := le_trans (div_nonneg (mul_nonneg (hpos i).le hc) hS.le)
      ((wmms_total_cost_bounds I hpos i (hnn i)).2)
    have : I.w i * I.cost i univ ≤ I.w i * ((Fintype.card N) * WMMS I i) := by
      calc I.w i * I.cost i univ ≤ WMMS I i * ∑ j, I.w j := hlow
        _ ≤ WMMS I i * ((Fintype.card N) * I.w i) := mul_le_mul_of_nonneg_left hsum hW0
        _ = I.w i * ((Fintype.card N) * WMMS I i) := by ring
    exact le_of_mul_le_mul_left this (hpos i)
  · have hb : bundle (fun _ : M => h) i = ∅ := by ext e; simp [bundle, Ne.symm hi]
    rw [hb]
    simp only [Instance.cost, Finset.sum_empty]
    have hW0 : 0 ≤ WMMS I i := le_trans
      (div_nonneg (mul_nonneg (hpos i).le (Finset.sum_nonneg (fun e _ => hnn i e))) hS.le)
      ((wmms_total_cost_bounds I hpos i (hnn i)).2)
    exact mul_nonneg (Nat.cast_nonneg _) hW0
