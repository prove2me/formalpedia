-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.closedStatement_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:42:46.012148+00:00
-- url     : https://prove2.me/submissions/c2b826e1-5c10-4bba-8e6a-7e18c345bcc0

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Theorems.hex_12.hex_be.Thm_Formalism_MainNotions_ThetaNormsAndLinks_familyStatement_of_pointwise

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
theorem _root_.solution (𝒞 : Formalism.MainNotions.FamClass)
    (h : ∀ (H : WeightAlgebra.KHyp) (C2h A2 CR CRd : ℝ), 2 ≤ CRd → ∀ (D : D7) (L : SizeData₂ D) (nch : NChoice D) (X : LiftErrorLocal.Loc D nch)
      (Z : Loc8 X) (CT : ℝ), Stmt D L X Z H C2h A2 CR CT CRd) : ClosedAbsoluteShare 𝒞 :=
  ⟨1, one_pos, fun _ _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun Fm CH _ _ H C2h A2 CR CRd hC =>
    familyStatement_of_pointwise hC (h H C2h A2 CR CRd hC) Fm CH⟩⟩
end Formalism.MainNotions.ThetaNormsAndLinks
