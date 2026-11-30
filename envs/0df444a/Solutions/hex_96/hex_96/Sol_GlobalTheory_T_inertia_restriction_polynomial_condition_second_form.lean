-- Prove2me | solution 1 for GlobalTheory.T.inertia_restriction_polynomial_condition_second_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:54:30.998139+00:00
-- url     : https://prove2.me/submissions/ed7021fe-79c5-4845-bc9d-0f9502d4c0d7

import Mathlib
import Definitions.hex_d2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaRestrictionPolynomialConditionSecondForm
import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_33.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaRestrictionPolynomialConditionSecondFormStatement
import Theorems.hex_f0.hex_c3.Thm_GlobalTheory_Cut_PolyInertia_main
import Theorems.hex_13.hex_11.Thm_GlobalTheory_Cut_PolynomialInertiaAction_main
import Theorems.hex_8d.hex_1b.Thm_GlobalTheory_CycUnram_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (Xs : Set (D.nd.X i)) (S : IdempotentChoiceData D.nd i), GoodR D.nd i r → Formalism.MainNotions.IdempotentChoiceDepthZero.IsOrthogonalIdempotentDecomposition D.nd r ρ π S → π ∈ Xs → ∀ v ∈ D.nd.S i, PolyAt i r Xs π v → ∀ c : Fin D.R.t, resIne i (cocChi i r S Xs c) v = ⊥ := by
  first | exact @GlobalTheory.Cut.PolynomialInertiaAction.main | exact GlobalTheory.Cut.PolynomialInertiaAction.main | (intros; apply GlobalTheory.Cut.PolynomialInertiaAction.main <;> assumption)
end _root_.GlobalTheory.T
