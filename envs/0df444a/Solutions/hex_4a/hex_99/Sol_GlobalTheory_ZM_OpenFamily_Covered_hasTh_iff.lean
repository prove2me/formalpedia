-- Prove2me | solution 1 for GlobalTheory.ZM.OpenFamily.Covered.hasTh_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:05:28.653178+00:00
-- url     : https://prove2.me/submissions/685160b4-ad4d-41ab-ab4a-a945c8fa3795

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f1.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectNearGoodPrimeStatement
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenericObjectMinimalPrimeModuliChartStatement
import Definitions.hex_60.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyThetaCoordinateSchemeDataStatement
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescent
import Definitions.hex_5e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancel
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_57.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointsVanishingIdealRadicalHomogeneous
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnitStatement
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibresStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSectionCoordinateVectorOfLocallyOnRingStatement
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCoverStatement
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Definitions.hex_40.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyThetaFamilyOverOpenClosure
import Theorems.hex_c4.hex_1c.Thm_GlobalTheory_ZM_OpenFamily_secCoord_bc
import Theorems.hex_ba.hex_47.Thm_GlobalTheory_ZM_OpenFamily_secCoord_unit
import Theorems.hex_a0.hex_e9.Thm_GlobalTheory_ZM_OpenFamily_hasTh_of_secCoord
import Theorems.hex_aa.hex_26.Thm_GlobalTheory_ZM_OpenFamily_span_of_secCoord
import Theorems.hex_2a.hex_3e.Thm_GlobalTheory_ZM_OpenFamily_Covered_exists_local
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_81.hex_42.Thm_GlobalTheory_T_isSectionCoordinateVector_of_locally_on_ring
import Theorems.hex_d4.hex_cc.Thm_GlobalTheory_T_thetaConstants_unique_up_to_unit
import Theorems.hex_73.hex_9b.Thm_GlobalTheory_ThetaClosed_hasTh_of_local
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_eb.hex_01.Thm_GlobalTheory_hasTh_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.OpenFamily
open GlobalTheory.ThetaClosed
variable {o : Type} [CommRing o] {g N' n : ℕ} {J : Type} {b : TBase o (N' ^ 2)} {em : o →+* ℂ}
  {C : TObj g (N' ^ 2) J b (spMap em) → Prop}
  {I : Ideal (MvPolynomial (Ix g (N' ^ 2)) o)} {Y : MMPre n N' I}
  {Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} {κ : ℕ}
  {U : Y.MM.Opens} {univ : TObj g (N' ^ 2) J b (U.ι ≫ Y.s)}
namespace GlobalTheory.ZM.OpenFamily
namespace Covered
theorem _root_.solution (h : Covered Mat κ univ) (h₁ : Out.Laws) (h₂ : Out.Laws2) (ho : Odd N') (R : Type)
    [CommRing R] (z : Sp R ⟶ U.toScheme) (v : Ix g (N' ^ 2) → R) :
    univ.HasTh z v ↔ SecCoord Y.de Y.th (z ≫ U.ι) v := by
  constructor
  · intro ht
    have loc : ∀ p : PrimeSpectrum R, ∃ f ∉ p.asIdeal,
        SecCoord Y.de Y.th (spMap (algebraMap R (Localization.Away f)) ≫ z ≫ U.ι)
          (fun a => algebraMap R (Localization.Away f) (v a)) := by
      intro p
      obtain ⟨f, hf, w, hw1, hw2⟩ := h.exists_local h₂ z p
      have hb := GlobalTheory.hasTh_baseChange h₂ _ _ _ _ _ _ _ univ _ _ (algebraMap R (Localization.Away f)) z v ht
      obtain ⟨u, hu⟩ := GlobalTheory.T.thetaConstants_unique_up_to_unit h₁ h₂ _ _ _ _ _ _ _ univ _ _ _ _ hw1 hb (span_of_secCoord hw2)
      refine ⟨f, hf, ?_⟩
      have e : (fun a => algebraMap R (Localization.Away f) (v a)) = fun a => (u : Localization.Away f) * w a :=
        funext hu
      rw [e]; exact secCoord_unit hw2 u
    have hspan : Ideal.span (Set.range v) = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨f, hf, hsc⟩ := loc ⟨M, hM.isPrime⟩
      have h1 := span_of_secCoord hsc
      have h2 : Ideal.map (algebraMap R (Localization.Away f)) M = ⊤ := by
        rw [eq_top_iff, ← h1, Ideal.span_le]
        rintro _ ⟨a, rfl⟩
        exact Ideal.mem_map_of_mem _ (hle (Ideal.subset_span ⟨a, rfl⟩))
      have hdis : Disjoint (Submonoid.powers f : Set R) (M : Set R) := by
        rw [Set.disjoint_left]
        rintro _ ⟨n, rfl⟩ hn
        exact hf (hM.isPrime.mem_of_pow_mem n hn)
      exact (IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) (Localization.Away f) M
        hM.isPrime hdis).ne_top h2
    refine GlobalTheory.T.isSectionCoordinateVector_of_locally_on_ring _ Y.de _ Y.th R (z ≫ U.ι) v Y.isLB hspan (fun p => ?_)
    obtain ⟨f, hf, hsc⟩ := loc p
    refine ⟨Localization.Away f, inferInstance, algebraMap R (Localization.Away f), ?_, ?_, hsc⟩
    · first
      | infer_instance
      | (unfold spMap; infer_instance)
    · change p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away f)))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
      exact hf
  · intro hs
    refine GlobalTheory.ThetaClosed.hasTh_of_local univ ho (fun q hq => ?_)
    obtain ⟨f, hf, w, hw1, hw2⟩ := h.exists_local h₂ z ⟨q, hq⟩
    exact ⟨f, hf, hasTh_of_secCoord hw2 (secCoord_bc hs _) hw1⟩
end Covered
end GlobalTheory.ZM.OpenFamily
