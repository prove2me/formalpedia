-- Prove2me | solution 1 for GlobalTheory.T.noDetectedSubgroupTowerRat_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:30:44.26494+00:00
-- url     : https://prove2.me/submissions/d897f6e8-847a-499a-9aaa-984d60865cac

import Mathlib
import Definitions.hex_a7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoDetectedSubgroupTowerRatProof
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_40.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoDetectedSubgroupTowerRatProofStatement
import Theorems.hex_0f.hex_ac.Thm_GlobalTheory_PMon_Ram_noTowerQ_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : NoTowerQ := by
  first | exact @GlobalTheory.PMon.Ram.noTowerQ_holds | exact GlobalTheory.PMon.Ram.noTowerQ_holds | (intros; apply GlobalTheory.PMon.Ram.noTowerQ_holds <;> assumption)
end _root_.GlobalTheory.T
