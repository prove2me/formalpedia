-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.etaD_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:22:13.816053+00:00
-- url     : https://prove2.me/submissions/83c93504-4cb7-4957-8ca3-119ebbca3fc6

import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Definitions.hex_6b.hex_b2.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory
import Theorems.hex_fb.hex_e9.Thm_V7_Stage4AboveTwoFinalTrial_delta_pos
import Theorems.hex_6b.hex_d5.Thm_V7_Stage4AboveTwo_conjugate_pos


set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution {p eps M D : ℝ} (hp : 2 < p) (heps : 0 < eps)
    (hM : 0 < M) (hD : 0 < D) : 0 < etaD p eps M D := by
  exact div_pos (Real.rpow_pos_of_pos (delta_pos heps hM hD) _)
    (Stage4AboveTwo.conjugate_pos hp)
end V7.Stage4AboveTwoFinalTrial
