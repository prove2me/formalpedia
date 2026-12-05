-- Prove2me | solution 1 for GlobalTheory.T.typeSpaceProjectionEigen_of_localisedFormsSection
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:28:11.995136+00:00
-- url     : https://prove2.me/submissions/b7408828-1d1a-40d9-93bf-2d29edeb4196

import Mathlib
import Definitions.hex_4a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionEigenOfLocalisedFormsSection
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_ab.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionEigenOfLocalisedFormsSectionStatement
import Theorems.hex_09.hex_8b.Thm_GlobalTheory_PendOf_PrTypeProof_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, (∀ i, Nonempty (Sec D i)) → PrType D := by
  first | exact @GlobalTheory.PendOf.PrTypeProof.main | exact GlobalTheory.PendOf.PrTypeProof.main | (intros; apply GlobalTheory.PendOf.PrTypeProof.main <;> assumption)
