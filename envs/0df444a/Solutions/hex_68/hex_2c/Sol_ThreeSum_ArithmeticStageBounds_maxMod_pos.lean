-- Prove2me | solution 1 for ThreeSum.ArithmeticStageBounds.maxMod_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:02:04.50974+00:00
-- url     : https://prove2.me/submissions/aa40ef05-c240-442d-ba5d-2cbe41e50479

import Definitions.hex_3b.hex_e7.Def_Submission_ThreeSum_ModuloCosts
import Definitions.hex_18.hex_00.Def_Submission_ThreeSum_BudgetTime
import Definitions.hex_b8.hex_e3.Def_Submission_ThreeSum_ArithmeticStageBounds
import Theorems.hex_35.hex_51.Thm_ThreeSum_Scales_primeWindow_ge_two
import Theorems.hex_ce.hex_43.Thm_ThreeSum_Scales_radix_pos


set_option autoImplicit false
open ThreeSum ThreeSum.ArithmeticStageBounds
open Filter Real Parameters Scales BandScales CostLedger HierarchyScales
  MassScales StageBounds UniformStageBounds ModuloCosts
open scoped Topology
set_option maxHeartbeats 1000000
namespace ThreeSum.ArithmeticStageBounds
theorem _root_.solution (n : ℕ) : 0 < maxMod n := by
  unfold maxMod
  exact Nat.mul_pos (radix_pos n) (Nat.pow_pos (by have := primeWindow_ge_two n; omega))
end ThreeSum.ArithmeticStageBounds
