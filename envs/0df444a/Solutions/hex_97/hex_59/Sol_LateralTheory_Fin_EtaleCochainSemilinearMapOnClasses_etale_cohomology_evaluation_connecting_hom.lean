-- Prove2me | solution 1 for LateralTheory.Fin.EtaleCochainSemilinearMapOnClasses.etale_cohomology_evaluation_connecting_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:48:17.321093+00:00
-- url     : https://prove2.me/submissions/d2897aa0-dccd-4f80-a9aa-ab88e8dfaee5

import Definitions.hex_ba.hex_51.Def_Development_EtaleCohomology_TateTwists_PpEvBasicPf
import Definitions.hex_51.hex_a1.Def_Development_EtaleCohomology_TateTwists_PpEvMkPf
import Definitions.hex_a9.hex_59.Def_Development_EtaleCohomology_TateTwists_PpEvDeltaPf
import Definitions.hex_84.hex_95.Def_Development_EtaleCohomology_TateTwists_EtaleSemilinearCohomologyOperationExistsOfEvalua
import Definitions.hex_93.hex_89.Def_Development_EtaleCohomology_TateTwists_EtaleCohomologyEvaluationConnectingHom
import Theorems.hex_e8.hex_31.Thm_LateralTheory_EtaleFoundations_pp_ev_delta_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleCochainSemilinearMapOnClasses
namespace LateralTheory.Fin.EtaleCochainSemilinearMapOnClasses
theorem _root_.solution : LateralTheory.EtaleFoundations.pp_ev_delta := by
  apply LateralTheory.EtaleFoundations.pp_ev_delta_of
end LateralTheory.Fin.EtaleCochainSemilinearMapOnClasses
