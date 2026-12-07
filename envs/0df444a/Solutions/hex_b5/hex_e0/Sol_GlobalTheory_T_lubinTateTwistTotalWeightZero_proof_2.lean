-- Prove2me | solution 2 for GlobalTheory.T.lubinTateTwistTotalWeightZero_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:53:25.804545+00:00
-- url     : https://prove2.me/submissions/4bd9d48d-3ea1-4690-ba15-6a042d511a3b

import Mathlib
import Definitions.hex_a5.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateTwistTotalWeightZeroProof
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateTwistTotalWeightZeroProofStatement
import Theorems.hex_46.hex_84.Thm_GlobalTheory_PMon_twistStep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : TwistStep := by
  first | exact @GlobalTheory.PMon.twistStep | exact GlobalTheory.PMon.twistStep | (intros; apply GlobalTheory.PMon.twistStep <;> assumption)
end _root_.GlobalTheory.T
