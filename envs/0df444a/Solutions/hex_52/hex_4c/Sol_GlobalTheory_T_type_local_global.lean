-- Prove2me | solution 1 for GlobalTheory.T.type_local_global
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:16:59.265554+00:00
-- url     : https://prove2.me/submissions/d6bb73af-8d60-49ad-99e7-9ac7255cdb7c

import Mathlib
import Definitions.hex_80.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeLocalGlobal
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeLocalGlobalStatement
import Theorems.hex_6c.hex_be.Thm_GlobalTheory_TypeAbove_main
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
theorem solution : ∀ (D : D7) (P : PairedCharacterCondition.Pend D), PairedCharacterCondition.admDZ P → SumRepresentations.tie0 D → WDAbove D → TypeLGC P := by
  first | exact @GlobalTheory.TypeAbove.main | exact GlobalTheory.TypeAbove.main | (intros; apply GlobalTheory.TypeAbove.main <;> assumption)
