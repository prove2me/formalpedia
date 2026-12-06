-- Prove2me | solution 1 for GlobalTheory.ZM.exists_family_over_MMPre
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:16:35.12272+00:00
-- url     : https://prove2.me/submissions/5c90cac0-7894-4109-b572-a0c8e2b9efb1

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftClosedImmersionOfDense
import Definitions.hex_af.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullbackStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullbackStatement
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnitStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasThStatement
import Definitions.hex_e8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFamilyFromVeryDensePointsStatement
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescent
import Definitions.hex_b4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VeryDenseClosedPointObjectsOfMinimalPrimesStatement
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenericObjectMinimalPrimeModuliChartStatement
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibresStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSectionCoordinateVectorOfLocallyOnRingStatement
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Definitions.hex_4c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapeOfGenericPointStatement
import Definitions.hex_5d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfAmpleGeometricFibresAbelianSchemeStatement
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCoverStatement
import Definitions.hex_00.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFamilyOverThetaPointScheme
import Theorems.hex_bb.hex_87.Thm_GlobalTheory_FamGlue_exists_glued
import Theorems.hex_ce.hex_2b.Thm_GlobalTheory_FamGlue_exists_spMap
import Theorems.hex_ba.hex_c8.Thm_GlobalTheory_FamGlue_hasTh_pull
import Theorems.hex_a0.hex_76.Thm_GlobalTheory_FamGlue_range_spMap_field
import Theorems.hex_90.hex_dd.Thm_GlobalTheory_FamGlue_retype
import Theorems.hex_da.hex_69.Thm_GlobalTheory_FamGlue_shape_of_minimalPrimes
import Theorems.hex_22.hex_c6.Thm_GlobalTheory_FamGlue_shape_pull
import Theorems.hex_62.hex_72.Thm_GlobalTheory_FamGlue_tpull
import Theorems.hex_80.hex_a7.Thm_GlobalTheory_T_exists_generic_object_minimalPrime_moduli_chart
import Theorems.hex_e3.hex_ea.Thm_GlobalTheory_T_exists_theta_family_from_very_dense_points
import Theorems.hex_52.hex_d6.Thm_GlobalTheory_T_veryDense_closedPoint_objects_of_minimalPrimes
import Theorems.hex_c6.hex_3b.Thm_P2M_GlobalTheory_ThetaClosed_spMap_comp__cc2d372c5419
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM
open FamGlue ThetaClosed
theorem solution : Out.Laws → Out.Laws2 → (∀ (g n : ℕ) (J : Type) (w w' : J), n.Prime → Odd n → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (o : Type) [CommRing o] (b : TBase o ((n ^ j) ^ 2)) (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Finite (IsLocalRing.ResidueField V)] [Field K] [CharZero K] [Algebra V K] [IsFractionRing V K] (β : o →+* V) (t : TObj g ((n ^ j) ^ 2) J b (spMap (algebraMap V K) ≫ spMap β)) (v : Ix g ((n ^ j) ^ 2) → V), t.Prim w w' → t.HasTh (𝟙 _) (fun a => algebraMap V K (v a)) → Coset n (n ^ j) v (IsLocalRing.maximalIdeal V) → ∃ (V' K' : Type) (_ : CommRing V') (_ : IsDomain V') (_ : IsDiscreteValuationRing V') (_ : Field K') (_ : Algebra V' K') (_ : IsFractionRing V' K') (φ : V →+* V') (ψ : K →+* K') (t' : TObj g ((n ^ j) ^ 2) J b (spMap φ ≫ spMap β)) (tK : TObj g ((n ^ j) ^ 2) J b (spMap (algebraMap V' K') ≫ spMap φ ≫ spMap β)), IsLocalHom φ ∧ ψ.comp (algebraMap V K) = (algebraMap V' K').comp φ ∧ TMap tK t (spMap ψ) ∧ TMap tK t' (spMap (algebraMap V' K')) ∧ t'.HasTh (𝟙 _) (fun a => φ (v a))) → ∀ (g : ℕ) (J : Type) [Finite J] (Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (κ n : ℕ) (w w' : J), n.Prime → Odd n → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (o : Type) [CommRing o] (b : TBase o ((n ^ j) ^ 2)) (em : o →+* ℂ) (C : TObj g ((n ^ j) ^ 2) J b (spMap em) → Prop) (d : ℕ), ArBase em → GoodClass em C Mat κ w w' d → ∀ Y : MMPre n (n ^ j) (thIdeal em C), ∃ t : TObj g ((n ^ j) ^ 2) J b Y.s, Dense (fromSet em C t) ∧ t.Shape Mat κ ∧ (∀ (R : Type) [CommRing R] (x : Sp R ⟶ Y.MM) (v : Ix g ((n ^ j) ^ 2) → R), t.HasTh x v ↔ SecCoord Y.de Y.th x v) ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ Y.MM) (t' : TObj g ((n ^ j) ^ 2) J b (x ≫ Y.s)) v, t'.Shape Mat κ → t'.HasTh (𝟙 _) v → SecCoord Y.de Y.th x v → TMap t' t x := by
  intro h₁ h₂ crit g J _ Mat κ n w w' hn ho
  obtain ⟨j₁, H₁⟩ := T.exists_theta_family_from_very_dense_points h₁ h₂ g J Mat κ n hn ho
  obtain ⟨j₂, H₂⟩ := T.veryDense_closedPoint_objects_of_minimalPrimes h₁ h₂ crit g J Mat κ n w w' hn ho
  obtain ⟨j₃, H₃⟩ := T.exists_generic_object_minimalPrime_moduli_chart h₁ h₂ g J Mat κ n w w' hn ho
  refine ⟨max (max j₁ j₂) (max j₃ 2), fun j hj o _ b em C d hb hC Y => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hj
  have : IsDedekindDomain o := hb.1
  have := Y.reduced
  have := Y.flat
  have lft : LocallyOfFiniteType Y.s := by
    obtain ⟨N, i, hi, -, e⟩ := Y.qproj
    have := isProper_str o N
    rw [← e]; infer_instance
  have : IsLocallyNoetherian Y.MM := LocallyOfFiniteType.isLocallyNoetherian Y.s
  refine exists_glued h₁ h₂ ho.pow hn.two_le (pow_dvd_pow n hj.2.2) Y.s Y.de Y.isLB Y.th fun R _ x v hx hv => ?_
  have hred : _root_.IsReduced R := (affine_isReduced_iff (CommRingCat.of R)).1 (isReduced_of_isOpenImmersion x)
  have a₁ : LocallyOfFiniteType (x ≫ Y.s) := inferInstance
  have a₂ : Flat (x ≫ Y.s) := inferInstance
  generalize hs : x ≫ Y.s = s at a₁ a₂
  obtain ⟨β, rfl⟩ := exists_spMap s
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at a₁
  rw [HasRingHomProperty.Spec_iff (P := @Flat)] at a₂
  letI := β.toAlgebra
  have ft : Algebra.FiniteType o R := a₁
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing o R
  have gen := H₃ j hj.2.1 o b em C d hb hC Y R β x v hx hs hv
  obtain ⟨t, ht, hu⟩ := H₁ j hj.1.1 o b R β v (H₂ j hj.1.2 o b em C d hb hC R v ft hred a₂ (Y.loc R β x v hs hv)
    fun q hq => by
      obtain ⟨K, _, y, e, tq, tc, c₁, -, -, -, c₂, c₃, c₄⟩ := gen q hq
      exact ⟨K, _, y, tq, c₁, c₂, c₃, c₄⟩)
  have gen' : ∀ q ∈ minimalPrimes R, ∃ (K : Type) (_ : Field K) (y : R →+* K)
      (t' : TObj g ((n ^ j) ^ 2) J b (spMap y ≫ spMap β)), RingHom.ker y = q ∧ TMap t' t (spMap y) ∧ t'.Shape Mat κ ∧
        FromC em C t (spMap y) := fun q hq => by
    obtain ⟨K, _, y, e, tq, tc, c₁, c₂, c₃, c₄, c₅, -, c₆⟩ := gen q hq
    let i := algebraMap K (AlgebraicClosure K)
    obtain ⟨t', ht'⟩ := tpull tq (spMap i) (spMap (i.comp y) ≫ spMap β) (by rw [← Category.assoc, spMap_comp'])
    have hm := hu _ (i.comp y) t' (shape_pull ht' c₅) (hasTh_pull h₂ ht' c₆)
    obtain ⟨t₀, -, h₀⟩ := retype (spMap_comp' β y) tq
    refine ⟨_, inferInstance, i.comp y, t', ?_, hm, shape_pull ht' c₅, K, _, y.comp β, i, e, t₀, t', tc, c₂, ?_, hm,
      h₀ _ _ _ _ ht', h₀ _ _ _ _ c₄, c₃⟩
    · rw [← c₁, ← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot i).1 i.injective]
      rfl
    · rw [spMap_comp', spMap_comp', RingHom.comp_assoc]
  refine ⟨t, fun p => ?_, shape_of_minimalPrimes h₁ h₂ t fun q hq => ?_, ht, hu⟩
  · obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := (show PrimeSpectrum R from p).asIdeal) bot_le
    obtain ⟨K, _, y, t', rfl, -, -, c⟩ := gen' q hq
    refine closure_mono (s := {(⟨RingHom.ker y, RingHom.ker_isPrime y⟩ : PrimeSpectrum R)}) ?_
      ((PrimeSpectrum.le_iff_mem_closure _ _).1 hle)
    rintro _ rfl
    exact ⟨K, _, spMap y, (range_spMap_field y).ge rfl, c⟩
  · obtain ⟨K, _, y, t', c₁, c₂, c₃, -⟩ := gen' q hq
    exact ⟨K, _, y, _, t', c₁, c₂, c₃⟩
