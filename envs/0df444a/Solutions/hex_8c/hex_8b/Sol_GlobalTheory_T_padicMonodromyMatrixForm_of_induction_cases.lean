-- Prove2me | solution 1 for GlobalTheory.T.padicMonodromyMatrixForm_of_induction_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:15:26.717521+00:00
-- url     : https://prove2.me/submissions/2d5271e5-7447-4b53-a5ff-f44352b07ede

import Mathlib
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicMonodromyMatrixFormOfInductionCases
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_f8.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicMonodromyMatrixFormOfInductionCasesStatement
import Theorems.hex_10.hex_c2.Thm_GlobalTheory_PMon_matThm_of_steps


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
theorem _root_.solution : FrameEx → TwistStep → SenStep → RedStep → ModStep → MatThm := by
  first | exact @GlobalTheory.PMon.matThm_of_steps | exact GlobalTheory.PMon.matThm_of_steps | (intros; apply GlobalTheory.PMon.matThm_of_steps <;> assumption)
end _root_.GlobalTheory.T
