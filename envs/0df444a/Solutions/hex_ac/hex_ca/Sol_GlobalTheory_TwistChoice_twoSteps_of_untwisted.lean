-- Prove2me | solution 1 for GlobalTheory.TwistChoice.twoSteps_of_untwisted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:21:19.718746+00:00
-- url     : https://prove2.me/submissions/1d6b39e9-97e3-45ef-8c71-e89d5b731b51

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_c3.hex_73.Thm_GlobalTheory_TwistChoice_Follows_refl
import Theorems.hex_e5.hex_65.Thm_GlobalTheory_TwistChoice_SameExport_refl
import Theorems.hex_f3.hex_bb.Thm_GlobalTheory_TwistChoice_SameField_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}
namespace GlobalTheory.TwistChoice
theorem _root_.solution (A : Finset ℕ) (E : IntegralHeckeForms.XD D) (h : ∀ w, ¬ TwistedAt D w) (hG : IsGalois ℚ ↥D.LL0)
    (hc : ReadElsewhere D) : TwoSteps (fun D₁ E₁ V => ReadElsewhere D₁ ∧ Rebuild (fun D' _ => D' = D) D₁ E₁ V) A D E := fun U hU =>
  ⟨D, E, .refl D E, hG, fun _ _ _ _ ⟨w, hw, _⟩ => absurd hw (h w), fun p hp => let ⟨w, hw, _⟩ := (hU.1 p hp).1; absurd hw (h w), hc,
    fun t sd ψ _ _ _ => ⟨D, E, t, sd, ψ, rfl, .refl D, .refl D, HEq.rfl, fun w => absurd w.2 (h _), HEq.rfl,
      fun w => absurd w.2 (h _), fun a => absurd (D.nd.w_tw a) (h _)⟩⟩
end GlobalTheory.TwistChoice
