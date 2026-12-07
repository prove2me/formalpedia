-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_filter_linear_combination
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T11:40:44.666849+00:00
-- url     : https://prove2.me/submissions/386a2f51-70e8-452d-82ae-68738c2907c1

import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {L : ℕ} (T : E →L[ℂ] F) (hT : ∀ v, ‖T v‖ ≤ ‖v‖)
    (u : Fin L → E) (x : E) (v : F) (k : Fin L) (c : EuclideanSpace ℂ (Fin L))
    {ε r : ℝ} (hε : 0 ≤ ε)
    (hx : ‖x - ∑ j : Fin L, c j • u j‖ ≤ r)
    (hU : ∀ j, ‖T (u j) - (if j = k then v else 0)‖ ≤ ε) :
    ‖T x - c k • v‖ ≤ r+Real.sqrt (L:ℝ)*‖c‖*ε := by
  let z := ∑ j : Fin L, c j • u j
  have H : T z - c k • v =
      ∑ j : Fin L, c j • (T (u j) - (if j = k then v else 0)) := by
    have H₁ : (∑ j : Fin L, c j • (if j = k then v else 0)) = c k • v := by
      classical
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    rw [show (∑ j : Fin L, c j • (T (u j) - (if j = k then v else 0))) =
      (∑ j : Fin L, c j • T (u j)) - ∑ j : Fin L, c j • (if j = k then v else 0) by
        simp only [smul_sub,Finset.sum_sub_distrib], H₁]
    unfold z
    simp
  have hc : (∑ j : Fin L, ‖c j‖) ≤ Real.sqrt (L:ℝ)*‖c‖ := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
      (fun j => ‖c j‖) (fun _ => (1:ℝ))
    have hn : (∑ j : Fin L, ‖c j‖)^2 ≤ (L:ℝ)*‖c‖^2 := by
      simpa only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← EuclideanSpace.norm_sq_eq,
        mul_comm (‖c‖^2),mul_one] using H
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact hn
  calc
    ‖T x-c k • v‖ ≤ ‖T x-T z‖+‖T z-c k • v‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ r+(∑ j : Fin L, ‖c j‖)*ε := by
      rw [← map_sub,H]
      apply add_le_add ((hT _).trans hx)
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hU j) (norm_nonneg _)
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hc hε) _
