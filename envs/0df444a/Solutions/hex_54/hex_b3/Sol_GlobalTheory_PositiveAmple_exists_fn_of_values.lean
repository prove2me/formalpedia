-- Prove2me | solution 1 for GlobalTheory.PositiveAmple.exists_fn_of_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:33:14.035067+00:00
-- url     : https://prove2.me/submissions/3563574b-d178-40a4-b5fe-e65fa49d78d2

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_6c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_UnimodularAndTangentOfIsAH
import Definitions.hex_29.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EvalDivOfIsHomogeneous
import Definitions.hex_19.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RelAmpleThetaBundleProjectiveModel
import Definitions.hex_a1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsThetaSeriesApplyNeZeroOfLargeForm
import Definitions.hex_99.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivOfLifting
import Definitions.hex_38.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HermFormSwapOfIsHermitian
import Definitions.hex_28.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsMonHomOfComplementary
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfHermFormPos
import Theorems.hex_b7.hex_09.Thm_GlobalTheory_PositiveAmple_ext_of_values
import Theorems.hex_09.hex_1b.Thm_GlobalTheory_PositiveAmple_le_of_values
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_65.hex_fe.Thm_GlobalTheory_top_le_preimage_mono
import Theorems.hex_5e.hex_d2.Thm_P2M_GlobalTheory_valAt__map_238ef0722272
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PositiveAmple
namespace GlobalTheory.PositiveAmple
theorem _root_.solution {X : Over (Sp ℂ)} [IsReduced X.left] [LocallyOfFiniteType X.hom]
    {Z : Type} (ex : Z → (𝟙_ (Over (Sp ℂ)) ⟶ X)) (hex : Function.Surjective ex) (U : X.left.Opens) (v : Z → ℂ)
    (hreg : ∀ z₀, ⊤ ≤ (ex z₀).left ⁻¹ᵁ U → ∃ (W : X.left.Opens) (φ : Γ(X.left, W)), W ≤ U ∧
      ⊤ ≤ (ex z₀).left ⁻¹ᵁ W ∧ ∀ z, ⊤ ≤ (ex z).left ⁻¹ᵁ W → valAt' (ex z).left W φ = v z) :
    ∃ a : Γ(X.left, U), ∀ z, ⊤ ≤ (ex z).left ⁻¹ᵁ U → valAt' (ex z).left U a = v z := by
  choose W φ hle hz hφ using fun z : {z // ⊤ ≤ (ex z).left ⁻¹ᵁ U} => hreg z.1 z.2
  have cov : U ≤ iSup W := le_of_values ex hex _ _ fun z h =>
    top_le_preimage_mono _ (le_iSup W ⟨z, h⟩) (hz ⟨z, h⟩)
  obtain ⟨a, ha, -⟩ := X.left.sheaf.existsUnique_gluing' W U (fun z => homOfLE (hle z)) cov φ (by
    intro p q
    refine ext_of_values ex hex _ _ _ fun z h => ?_
    obtain ⟨hp, hq⟩ := (top_le_preimage_inf (ex z).left _ _).1 h
    refine (valAt'_map (ex z).left _ (φ p) h).trans (Eq.trans ?_ (valAt'_map (ex z).left _ (φ q) h).symm)
    rw [hφ p z hp, hφ q z hq])
  refine ⟨a, fun z h => ?_⟩
  rw [← hφ ⟨z, h⟩ z (hz ⟨z, h⟩), ← ha ⟨z, h⟩]
  exact (valAt'_map (ex z).left _ a (hz ⟨z, h⟩)).symm
end GlobalTheory.PositiveAmple
