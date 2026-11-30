-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.dualR_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:58:03.355972+00:00
-- url     : https://prove2.me/submissions/cd30a438-e22f-455e-8b10-407371649201

import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Definitions.hex_6b.hex_b2.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (p eta : ℝ) (n : ℕ) (oracle : PairOracle d) :
    dualR p eta n oracle 0 = -(coeffB p eta n n n) • oracle.gradient 0 := by rw [dualR]
end V7.Stage4AboveTwoFinalTrial
