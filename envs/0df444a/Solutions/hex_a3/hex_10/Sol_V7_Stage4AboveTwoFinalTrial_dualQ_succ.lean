-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.dualQ_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:01:25.236157+00:00
-- url     : https://prove2.me/submissions/698304bd-0ce0-403b-9847-eae2d9331dc4

import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Definitions.hex_6b.hex_b2.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (p eta : ℝ) (n k : ℕ) (oracle : PairOracle d) :
    dualQ p eta n oracle (k + 1) = dualQ p eta n oracle k -
      increment p eta n (n - 1 - k) • aboveMirrorMap p (dualR p eta n oracle k) := by
  rw [dualQ]
end V7.Stage4AboveTwoFinalTrial
