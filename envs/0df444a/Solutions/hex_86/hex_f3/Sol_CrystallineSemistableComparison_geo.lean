-- Prove2me | solution 1 for CrystallineSemistableComparison.geo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:54:56.618169+00:00
-- url     : https://prove2.me/submissions/3e5f95fe-099b-43ae-bc2f-6f2fc5a5fddf

import Mathlib
import Definitions.hex_cb.hex_c6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_CompGood
import Definitions.hex_21.hex_ee.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_CompactSpaceOfIsProjOver
import Definitions.hex_bb.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_Geo
import Theorems.hex_e2.hex_ea.Thm_CrystallineSemistableComparison_geoMain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison
namespace CrystallineSemistableComparison
theorem _root_.solution : GeometricGenericComponents := geoMain
end CrystallineSemistableComparison
