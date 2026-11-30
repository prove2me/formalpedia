-- Prove2me | solution 1 for LateralTheory.Fin.EtaleCochainExistsOfNaturalEvaluation.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:45:22.398118+00:00
-- url     : https://prove2.me/submissions/21a33929-4b56-42ae-8428-1fd5df79dcbf

import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_99.hex_eb.Def_Development_EtaleCohomology_TateTwists_EtaleEvaluationMapConstructionOfComponents
import Theorems.hex_bf.hex_85.Thm_LateralTheory_Fin_EtaleCochainExistsOfNaturalEvaluation_etale_evaluation_map_construction_of_components

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleCochainExistsOfNaturalEvaluation
namespace LateralTheory.Fin.EtaleCochainExistsOfNaturalEvaluation
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleCochainExistsOfNaturalEvaluation := etale_evaluation_map_construction_of_components
end LateralTheory.Fin.EtaleCochainExistsOfNaturalEvaluation
