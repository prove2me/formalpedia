-- Prove2me | solution 1 for GlobalTheory.SupLaw.Model.offRange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:31.473229+00:00
-- url     : https://prove2.me/submissions/1bbaeef0-ee48-4db9-9b06-7a7b5bd0b3ce

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.SupLaw GlobalTheory.SupLaw.Model
open GlobalTheory.TwAll GlobalTheory.TwAll.Model
variable (D : D7)
variable (A : ∀ (i : D.ntw.Tw) (j : ℕ), ℕ → PlE D.host → Module.End (KK D i) (Pt D j → KK D i))
  (s : ∀ i : D.ntw.Tw, ℕ → KK D i)
namespace GlobalTheory.SupLaw.Model
theorem _root_.solution : OffRange (rec D A s) := fun i _ =>
  ⟨fun j hj _ =>
    haveI : IsEmpty (Pt D j) := ⟨fun y => hj y.2⟩
    inferInstanceAs (Subsingleton (Pt D j → KK D i)), fun _ _ => rfl⟩
end GlobalTheory.SupLaw.Model
