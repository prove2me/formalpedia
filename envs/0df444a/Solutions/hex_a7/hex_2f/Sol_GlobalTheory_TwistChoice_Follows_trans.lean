-- Prove2me | solution 1 for GlobalTheory.TwistChoice.Follows.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:22.965599+00:00
-- url     : https://prove2.me/submissions/54fa303e-2ae7-47e6-9d3d-bf630c758651

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_6c.hex_cc.Thm_GlobalTheory_TwistChoice_exists_heq
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_b8.hex_5b.Thm_GlobalTheory_TwistChoice_same_basic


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
namespace Follows
theorem _root_.solution (h : Follows D₀ E₀ D₁ E₁) (h' : Follows D₁ E₁ D E) : Follows D₀ E₀ D E := by
  obtain ⟨h1, h2, ⟨φ, h3⟩, h4⟩ := h
  obtain ⟨h1', h2', ⟨φ', h3'⟩, h4'⟩ := h'
  have ht := (same_basic h1.gal h1.set h1.frm).1
  refine ⟨h1.trans h1', h2.trans h2', ⟨φ.trans φ', fun i₀ i hi b x => ?_⟩, fun i₀ i hi => ?_⟩ <;>
    obtain ⟨i₁, h₁⟩ := exists_heq ht i₀
  · exact (h3 i₀ i₁ h₁ b x).trans (h3' i₁ i (h₁.symm.trans hi) b (φ x))
  · exact (h4 i₀ i₁ h₁).trans (h4' i₁ i (h₁.symm.trans hi))
end Follows
end GlobalTheory.TwistChoice
