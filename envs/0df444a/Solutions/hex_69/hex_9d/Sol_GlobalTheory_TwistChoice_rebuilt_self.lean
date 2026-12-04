-- Prove2me | solution 1 for GlobalTheory.TwistChoice.rebuilt_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:48.240617+00:00
-- url     : https://prove2.me/submissions/fac976bd-91cf-4d82-8d75-1223f33a6015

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
theorem _root_.solution {C : NChoice D} (E : IntegralHeckeForms.XD D) (ht : NChTie D C) {t : TwPl D → TwPack D} {sd : D.what₂.places.Pl → Bool}
    (h : Records C t sd) : SameExport D D ∧ SameField D D ∧ HEq E.Dat0 E.Dat0 ∧ NChTie D C ∧
      ∀ (w₁ : TwPl D) (w : D.what₂.places.Pl), HEq w₁.1 w → HEq (t w₁) (NChoicePack C w) ∧ sd w₁.1 = C.sd w :=
  ⟨.refl D, .refl D, HEq.rfl, ht, fun w₁ _ hw => eq_of_heq hw ▸ ⟨heq_of_eq (h w₁).1.symm, (h w₁).2.symm⟩⟩
end GlobalTheory.TwistChoice
