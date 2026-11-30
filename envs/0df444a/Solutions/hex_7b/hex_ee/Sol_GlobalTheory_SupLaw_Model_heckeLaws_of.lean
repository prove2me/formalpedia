-- Prove2me | solution 1 for GlobalTheory.SupLaw.Model.heckeLaws_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:27:32.937614+00:00
-- url     : https://prove2.me/submissions/4f9fc23c-a33e-4349-9665-3629069f8335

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
namespace GlobalTheory.SupLaw.Model
theorem _root_.solution (h1 : HkComm D) (h2 : OffRange D) : GlobalTheory.TwSys.HeckeLaws D.nexp := by
  intro i hi
  refine ⟨fun j b k P k' P' hk hk' => ?_, (h2 i hi).2⟩
  by_cases hj : j ∈ Finset.Icc 1 D.R.m
  · exact h1 i hi j hj b k P k' P' hk hk'
  · haveI := (h2 i hi).1 j hj b
    ext x
    exact Subsingleton.elim _ _
end GlobalTheory.SupLaw.Model
