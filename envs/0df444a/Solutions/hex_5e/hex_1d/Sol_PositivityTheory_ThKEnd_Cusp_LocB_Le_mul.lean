-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.LocB.Le.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:23:58.441625+00:00
-- url     : https://prove2.me/submissions/78d3e4ed-54a5-42d0-9b65-9c4c4adcfae9

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
import Theorems.hex_8d.hex_24.Thm_PositivityTheory_ThKEnd_Cusp_LocB_u_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.LocB
open ValuativeRel GlobalTheory.WeilM GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} {ϖ : kˣ}
namespace PositivityTheory.ThKEnd.Cusp.LocB
namespace Le
theorem _root_.solution {e f : ℤ} {x y : k} (hx : Le ϖ e x) (hy : Le ϖ f y) : Le ϖ (e + f) (x * y) := by
  unfold Le at *
  rw [map_mul, zpow_add₀ (u_pos ϖ).ne']
  exact mul_le_mul' hx hy
end Le
end PositivityTheory.ThKEnd.Cusp.LocB
