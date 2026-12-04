-- Prove2me | solution 1 for GlobalTheory.GenericKTriv.eq_one_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:05:39.490411+00:00
-- url     : https://prove2.me/submissions/d93eadea-5065-4412-b03c-0a4e8d9c8964

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_dd.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_AdelicGL2ExtOfLocalComponents
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_b3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowEqScaleAndExistsUniqueTorsion
import Definitions.hex_d2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubeProjectiveAbelianSchemeAffineBaseStatement
import Definitions.hex_c7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStrOfTrivTheta
import Definitions.hex_c2.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteFlatSurjectiveMulByNAbelianSchemeStatement
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RatioTranslate
import Definitions.hex_b1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubWeilPerfectOfGenericStatement
import Definitions.hex_1c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteSections
import Definitions.hex_81.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_KTrivOfGeometricPointsAndTangentsStatement
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_36.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOfGen
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_d9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_KrullDimLEAndIsLocalRingQuotientPow
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_7d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushHomBijective
import Theorems.hex_ac.hex_d7.Thm_GlobalTheory_GenericKTriv_eq_one_of_factor
import Theorems.hex_d9.hex_a0.Thm_GlobalTheory_GenericKTriv_exists_cover
import Theorems.hex_89.hex_11.Thm_GlobalTheory_ArtinReduction_exists_isGen_translDiff_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_5b.hex_83.Thm_GlobalTheory_exists_isGen_translDiff_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.AbLaw
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GenericKTriv
namespace GlobalTheory.GenericKTriv
theorem _root_.solution {O K R : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [CommRing R]
    [Algebra O R] (hi : Function.Injective (algebraMap O K)) (hj : ∀ a : O, a ≠ 0 → IsUnit (algebraMap O R a))
    {A : Over (Sp O)} [GrpObj A] {M : LB A.left} (hM : M.IsLB) (P : Out.PolAV (Sp K)) {φ : P.A.left ⟶ A.left}
    (h : IsGrpPullback P.A A (spMap (algebraMap O K)) φ) (e : LBIso P.L (M.pull φ)) (x : specO O R ⟶ A)
    (hx : Triv (Out.translDiff A M x)) : x = 1 := by
  obtain ⟨R', _, a, b, ha, hab⟩ := exists_cover _ hi _ hj
  let q : Over.mk (spMap a ≫ (specO O R).hom) ⟶ specO O R := Over.homMk (spMap a) rfl
  have hs : spMap a ≫ (specO O R).hom = spMap b ≫ spMap (algebraMap O K) := by
    show spMap a ≫ spMap (algebraMap O R) = _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hab]
  have h₁ : q ≫ x = 1 := eq_one_of_factor h hM P.isLB e P.ktriv (spMap b) hs _
    (ArtinReduction.exists_isGen_translDiff_comp A M q x hx)
  obtain ⟨_, _⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom a)).2 ha
  have : Epi (spMap a) := Flat.epi_of_flat_of_surjective _
  have h₂ : q ≫ x = q ≫ 1 := by rw [h₁, MonObj.comp_one]
  exact Over.OverMorphism.ext ((cancel_epi (spMap a)).1 (congrArg (fun z => z.left) h₂))
end GlobalTheory.GenericKTriv
