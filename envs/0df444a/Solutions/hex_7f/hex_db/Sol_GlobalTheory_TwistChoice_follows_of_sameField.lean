-- Prove2me | solution 1 for GlobalTheory.TwistChoice.follows_of_sameField
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:37:13.493237+00:00
-- url     : https://prove2.me/submissions/ffacf6f4-b636-40a5-9322-c4bca1abbb03

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_34.hex_3b.Thm_GlobalTheory_TwistChoice_SameField_basic
import Theorems.hex_6c.hex_cc.Thm_GlobalTheory_TwistChoice_exists_heq
import Theorems.hex_4f.hex_4f.Thm_P2M_GlobalTheory_TwistChoice_exists_heq__f789af7baf9d
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution (h : SameExport D₁ D) (h' : SameField D₁ D) (hE : HEq E₁.Dat0 E.Dat0) : Follows D₁ E₁ D E := by
  obtain ⟨h1, -, h2, -, h3⟩ := h'.basic h.gal h.set
  refine ⟨h, hE, h2, fun i₁ i hi => ⟨?_, ?_⟩⟩
  · rintro ⟨w₁, h4, h5⟩
    obtain ⟨w, hw⟩ := exists_heq h1 w₁
    exact ⟨w, (h'.tw _ _ hw).1 h4, ((h3 _ _ hw).2.1 _ _ hi true).1 h5⟩
  · rintro ⟨w, h4, h5⟩
    obtain ⟨w₁, hw⟩ := exists_heq' h1 w
    exact ⟨w₁, (h'.tw _ _ hw).2 h4, ((h3 _ _ hw).2.1 _ _ hi true).2 h5⟩
