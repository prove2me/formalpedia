-- Prove2me | solution 2 for CompanionTheory.ThKR.LL.csmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:34:39.915097+00:00
-- url     : https://prove2.me/submissions/c8bebe64-34f6-4c6b-8486-ad7de6139eb3

import Mathlib
import Definitions.hex_cc.hex_46.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_MetaDef
import Definitions.hex_5f.hex_d7.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_HasDerivAtSchwartzToL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix GlobalTheory.RealWeil CompanionTheory.ThKF.E Filter Topology
open scoped Real
open CompanionTheory CompanionTheory.ThKR CompanionTheory.ThKR.LL
variable {l : Type} [Fintype l]
theorem solution (r : ℝ) (x : L2 l) : (r : ℂ) • x = r • x := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
