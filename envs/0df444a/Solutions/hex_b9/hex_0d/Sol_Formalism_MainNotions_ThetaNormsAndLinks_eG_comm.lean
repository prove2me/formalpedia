-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.eG_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:03:58.607574+00:00
-- url     : https://prove2.me/submissions/d01f6d76-27ff-4f89-bed2-afc5f5d37363

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
namespace Formalism.MainNotions.ThetaNormsAndLinks
theorem _root_.solution (D : D7) (i : D.ntw.Tw) (j : ℕ) (b : Bool) (g : G0g D.nd) (x : D.nexp.Fm i j b) :
    D.nexp.actG i j b g (IntegralHeckeForms.eG D.nexp i j b x) = IntegralHeckeForms.eG D.nexp i j b (D.nexp.actG i j b g x) := by
  have h := congrArg (MonoidAlgebra.lift (FractionRing (D.ntw.O i))
    (Module.End (FractionRing (D.ntw.O i)) (D.nexp.Fm i j b)) (G0g D.nd)
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (D.nexp.actG i j b)))
    (D.nexp.eAlg_central i b (MonoidAlgebra.single g 1))
  rw [map_mul, map_mul, MonoidAlgebra.lift_single, one_smul] at h
  have h2 := congrArg (fun f => f x) h
  exact h2.symm
end Formalism.MainNotions.ThetaNormsAndLinks
