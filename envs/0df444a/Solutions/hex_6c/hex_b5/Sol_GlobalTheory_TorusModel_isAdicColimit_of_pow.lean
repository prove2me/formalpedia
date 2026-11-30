-- Prove2me | solution 1 for GlobalTheory.TorusModel.isAdicColimit_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:40:08.415644+00:00
-- url     : https://prove2.me/submissions/1e7bbe4a-2b3e-4fb9-baba-b7a531792c04

import Mathlib
import Definitions.hex_2f.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_ThmASt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a7.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifBaseChangeSt
import Definitions.hex_3b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InverseBundleGeneratorPointOfChartUnitsSections
import Definitions.hex_0d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GeneratorSchemeProperties
import Definitions.hex_35.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGrpObjSplitExtensionOfGenerators
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_56.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDiscreteValuationRingOfMaximalIdealEqSpa
import Definitions.hex_3e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsUnitNatCastSections
import Definitions.hex_67.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitSpecOfIsLocalRing
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitOfDisjointCover
import Definitions.hex_5e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitFiniteHenselianOfLocal
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_a3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharBundlePrimitive
import Definitions.hex_90.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsPointOfIffThick
import Definitions.hex_48.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorusExtensionOverCompleteLocalDvr
import Theorems.hex_0d.hex_bf.Thm_GlobalTheory_AdicColimit_isAdicColimit_of_factor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusModel
open GlobalTheory.AdicColimit
namespace GlobalTheory.TorusModel
theorem _root_.solution {R A : Type} [CommRing R] [CommRing A] (I : Ideal R) (φ : R →+* A) (n : ℕ)
    (h : ∀ a ∈ I ^ n, φ a = 0) : IsAdicColimit I (Over.mk (Spec.map (CommRingCat.ofHom φ))) := by
  refine isAdicColimit_of_factor n (Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift (I ^ (n + 1)) φ
    fun a ha => h a (Ideal.pow_le_pow_right (Nat.le_succ n) ha)))) ?_
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.lift_comp_mk]
  rfl
end GlobalTheory.TorusModel
