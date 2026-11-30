-- Prove2me | solution 1 for PositivityTheory.HtPt.Kftwo.Biq.coe_mk_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:40.713447+00:00
-- url     : https://prove2.me/submissions/6366816c-bcb8-4847-b011-9e23786476cf

import Mathlib
import Definitions.hex_0b.hex_9b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoDefs
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_59.hex_55.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHost
import Theorems.hex_b0.hex_60.Thm_PositivityTheory_HtPt_Kftwo_Biq_coe_W
import Theorems.hex_9b.hex_e6.Thm_PositivityTheory_HtPt_Kftwo_Biq_coe_J

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open PositivityTheory.HtPt.Kftwo.Biq
variable {F : Type} [Field F] [NumberField F] {m : ℕ} (B : Biq F m)
namespace PositivityTheory.HtPt.Kftwo.Biq
theorem _root_.solution (v : ℤ × ℤ × ℤ × ℤ) : algebraMap (𝓞 F) F (B.mk4 v) =
    v.1 + v.2.1 * B.w + v.2.2.1 * B.i + v.2.2.2 * (B.w * B.i) := by
  simp only [mk4, map_add, map_mul, map_intCast, coe_W, coe_J]
end PositivityTheory.HtPt.Kftwo.Biq
