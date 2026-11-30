-- Prove2me | solution 1 for LateralTheory.Fin.EtaleCochainExistsOfNaturalEvaluation.etale_evaluation_map_construction_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:38:34.016144+00:00
-- url     : https://prove2.me/submissions/7545371d-2f4b-48b5-bf48-b7b302369e0e

import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_99.hex_eb.Def_Development_EtaleCohomology_TateTwists_EtaleEvaluationMapConstructionOfComponents
import Theorems.hex_88.hex_4f.Thm_LateralTheory_EtaleFoundations_etale_chain_cochain_exists_of_eval_data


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
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleCochainExistsOfNaturalEvaluation := by
  apply LateralTheory.EtaleFoundations.etale_chain_cochain_exists_of_eval_data
end LateralTheory.Fin.EtaleCochainExistsOfNaturalEvaluation
