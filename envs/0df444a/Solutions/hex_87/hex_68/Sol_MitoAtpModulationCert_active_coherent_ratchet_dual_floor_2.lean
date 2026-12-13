-- Prove2me | solution 2 for MitoAtpModulationCert.active_coherent_ratchet_dual_floor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:44.718553+00:00
-- url     : https://prove2.me/submissions/7f3dec85-7a18-46a0-a45f-a8d683614410

import Mathlib
theorem solution (P_in P_maint P_atp P_loss : Int)
    (hM : 0 <= P_maint) (hA : 0 <= P_atp) (hL : 0 <= P_loss)
    (hBal : P_maint + P_atp + P_loss = P_in) :
    P_maint <= P_in /\ P_atp <= P_in /\ P_maint + P_atp <= P_in := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
