-- Prove2me | solution 1 for GlobalTheory.T.existsNonzeroFrobVectorResidueZero_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:56:26.215243+00:00
-- url     : https://prove2.me/submissions/733ba9fd-b5ff-4264-a72d-f439baf521de

import Mathlib
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNonzeroFrobVectorResidueZeroProof
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_96.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNonzeroFrobVectorResidueZeroProofStatement
import Theorems.hex_c0.hex_96.Thm_GlobalTheory_PMon_exII_holds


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
theorem _root_.solution : ExII := by
  first | exact @GlobalTheory.PMon.exII_holds | exact GlobalTheory.PMon.exII_holds | (intros; apply GlobalTheory.PMon.exII_holds <;> assumption)
end _root_.GlobalTheory.T
