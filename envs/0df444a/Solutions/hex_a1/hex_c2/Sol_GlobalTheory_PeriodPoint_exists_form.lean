-- Prove2me | solution 1 for GlobalTheory.PeriodPoint.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:53:30.86416+00:00
-- url     : https://prove2.me/submissions/fe251e09-7e18-4291-852d-4d9f93bbadc4

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EqZeroOfForallAlgHomComplex
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_7c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_HolFamilyOfIsPullback
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsConstOfCover
import Definitions.hex_b5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_WeilIsExpRiemannForm
import Definitions.hex_fb.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsOfDouble
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.PeriodPoint
open CechPic
namespace GlobalTheory.PeriodPoint
theorem _root_.solution {M V : Type} [AddCommGroup M] [AddCommGroup V] (P : M →+ V) (hP : Function.Injective P)
    (B : LinearMap.BilinForm ℤ M) (hB : Function.Bijective B) (Λ : Submodule ℤ V) (hΛ : ∀ z, z ∈ Λ ↔ z ∈ P.range) :
    ∃ Ef : LinearMap.BilinForm ℤ Λ, Function.Bijective Ef ∧
      ∀ a b (ha : P a ∈ Λ) (hb : P b ∈ Λ), Ef ⟨P a, ha⟩ ⟨P b, hb⟩ = B a b := by
  let φ : M ≃ₗ[ℤ] Λ := LinearEquiv.ofBijective
    (P.toIntLinearMap.codRestrict Λ fun a => (hΛ _).2 ⟨a, rfl⟩)
    ⟨fun a b h => hP (congrArg Subtype.val h), fun z => by
      obtain ⟨a, ha⟩ := (hΛ z).1 z.2
      exact ⟨a, Subtype.ext ha⟩⟩
  refine ⟨LinearMap.BilinForm.congr φ B, ?_, fun a b ha hb => ?_⟩
  · have : ⇑(LinearMap.BilinForm.congr φ B) = φ.symm.dualMap ∘ B ∘ φ.symm := by
      funext x; ext y; simp
    rw [this]
    exact φ.symm.dualMap.bijective.comp (hB.comp φ.symm.bijective)
  · have e : ∀ a (ha : P a ∈ Λ), φ.symm ⟨P a, ha⟩ = a := fun a _ => φ.symm_apply_apply a
    rw [LinearMap.BilinForm.congr_apply, e, e]
end GlobalTheory.PeriodPoint
