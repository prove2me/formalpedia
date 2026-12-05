-- Prove2me | solution 1 for PositivityTheory.RgHe.LowestKTypeModel.ofInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:53:31.716245+00:00
-- url     : https://prove2.me/submissions/5aa824b7-a6aa-4a8e-bf6f-9e700f5b8c9a

import Definitions.hex_49.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_LowestKTypeModel
import Definitions.hex_39.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_LowestQLeRank
import Definitions.hex_7a.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_Models
import Theorems.hex_f3.hex_49.Thm_PositivityTheory_RgHe_LowestKTypeUnitIntegral_of_integral_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.LowestKTypeModel
namespace PositivityTheory.RgHe.LowestKTypeModel
theorem _root_.solution : PositivityTheory.RgHe.OfInt := PositivityTheory.RgHe.LowestKTypeUnitIntegral.of_integral_holds
end PositivityTheory.RgHe.LowestKTypeModel
