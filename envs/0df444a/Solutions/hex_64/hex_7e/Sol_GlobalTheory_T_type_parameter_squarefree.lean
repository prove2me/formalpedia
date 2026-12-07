-- Prove2me | solution 1 for GlobalTheory.T.type_parameter_squarefree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:11:22.12349+00:00
-- url     : https://prove2.me/submissions/64c536ca-6cec-429a-b6e5-5d91d29ad6d4

import Mathlib
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeParameterSquarefree
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_6f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeParameterSquarefreeStatement
import Theorems.hex_5b.hex_1d.Thm_GlobalTheory_Pass_stepType_proof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
set_option maxHeartbeats 1000000
theorem solution : StepType := by
  first | exact @GlobalTheory.Pass.stepType_proof | exact GlobalTheory.Pass.stepType_proof | (intros; apply GlobalTheory.Pass.stepType_proof <;> assumption)
