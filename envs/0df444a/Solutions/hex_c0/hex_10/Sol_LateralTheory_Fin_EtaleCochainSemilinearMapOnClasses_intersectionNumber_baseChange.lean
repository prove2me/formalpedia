-- Prove2me | solution 1 for LateralTheory.Fin.EtaleCochainSemilinearMapOnClasses.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:52:37.560751+00:00
-- url     : https://prove2.me/submissions/dcee30b3-9b78-4c76-9677-65df97675196

import Definitions.hex_ba.hex_51.Def_Development_EtaleCohomology_TateTwists_PpEvBasicPf
import Definitions.hex_51.hex_a1.Def_Development_EtaleCohomology_TateTwists_PpEvMkPf
import Definitions.hex_a9.hex_59.Def_Development_EtaleCohomology_TateTwists_PpEvDeltaPf
import Definitions.hex_84.hex_95.Def_Development_EtaleCohomology_TateTwists_EtaleSemilinearCohomologyOperationExistsOfEvalua
import Definitions.hex_93.hex_89.Def_Development_EtaleCohomology_TateTwists_EtaleCohomologyEvaluationConnectingHom
import Theorems.hex_15.hex_bd.Thm_LateralTheory_Fin_EtaleCochainSemilinearMapOnClasses_etale_torsion_cohomology_operation_spec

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
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleCochainSemilinearMapOnClasses := etale_torsion_cohomology_operation_spec
end LateralTheory.Fin.EtaleCochainSemilinearMapOnClasses
