-- Prove2me | solution 1 for V7.Stage4AboveTwo.errorPower_mul_budgetExponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:36:43.884316+00:00
-- url     : https://prove2.me/submissions/ce8a7c25-c04e-4fa4-b7c6-097c1828bd93

import Definitions.hex_a2.hex_90.Def_V7_Proofs_Stage4AboveTwo_Geometry
import Definitions.hex_bc.hex_ed.Def_V7_Proofs_Stage4AboveTwo_Constants

set_option autoImplicit true
open V7 V7.Stage4AboveTwo
namespace V7.Stage4AboveTwo
theorem _root_.solution {p : ℝ} (hp : 2 < p) :
    aboveErrorPower p * aboveBudgetExponent p = 1 := by
  unfold aboveErrorPower aboveBudgetExponent
  field_simp [show p ≠ 0 by linarith, show p - 2 ≠ 0 by linarith]
end V7.Stage4AboveTwo
