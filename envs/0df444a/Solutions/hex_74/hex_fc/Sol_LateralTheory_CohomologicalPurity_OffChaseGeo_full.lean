-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.OffChaseGeo_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:14:58.20032+00:00
-- url     : https://prove2.me/submissions/10b9bf27-2981-4868-998b-f98917b8ad41

import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
import Definitions.hex_46.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_ResLECompIsoOpenInfPreimageHomNaturality
import Theorems.hex_9b.hex_11.Thm_LateralTheory_CohomologicalPurity_ocg_BR
import Theorems.hex_9a.hex_85.Thm_LateralTheory_CohomologicalPurity_ocg_BL
import Theorems.hex_44.hex_41.Thm_LateralTheory_CohomologicalPurity_ocg_AL
import Theorems.hex_e0.hex_33.Thm_LateralTheory_CohomologicalPurity_OffChaseGeo_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution : OffChaseGeo := OffChaseGeo_of ocg_AL ocg_BL ocg_BR
end LateralTheory.CohomologicalPurity
