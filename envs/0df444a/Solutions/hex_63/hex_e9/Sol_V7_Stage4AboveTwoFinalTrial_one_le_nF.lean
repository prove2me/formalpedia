-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.one_le_nF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:22:41.956061+00:00
-- url     : https://prove2.me/submissions/21551738-aa13-44ee-b90e-49c06f4df10c

import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Definitions.hex_6b.hex_b2.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory
import Theorems.hex_fb.hex_e9.Thm_V7_Stage4AboveTwoFinalTrial_delta_pos
import Theorems.hex_b6.hex_1f.Thm_V7_Stage4AboveTwo_hpConstant_pos


set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution {p eps M D : ℝ} (hp : 2 < p) (heps : 0 < eps)
    (hM : 0 < M) (hD : 0 < D) : 1 ≤ nF p eps M D := by
  apply Nat.ceil_pos.mpr
  exact Real.rpow_pos_of_pos
    (div_pos (Stage4AboveTwo.hpConstant_pos hp) (delta_pos heps hM hD)) _
end V7.Stage4AboveTwoFinalTrial
