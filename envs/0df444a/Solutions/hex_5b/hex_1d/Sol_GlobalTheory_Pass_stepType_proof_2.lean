-- Prove2me | solution 2 for GlobalTheory.Pass.stepType_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:25:26.720253+00:00
-- url     : https://prove2.me/submissions/93e06d29-f2af-4a41-9ef9-5165309960b8

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeLocalGlobalStatement
import Definitions.hex_65.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneAboveStatement
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeParameterSquarefree
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_52.hex_4c.Thm_GlobalTheory_T_type_local_global
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_T_weil_deligne_above


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
namespace _root_.GlobalTheory.Pass
theorem _root_.solution : StepType := by
  intro D P hDZ h0 h1 h2 h5
  exact GlobalTheory.T.type_local_global D P hDZ h0 (GlobalTheory.T.weil_deligne_above D h0 h1 h2 h5)
end _root_.GlobalTheory.Pass
