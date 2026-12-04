-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec.short_vectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:14:33.679069+00:00
-- url     : https://prove2.me/submissions/7a02c161-80ba-4bb2-b30b-942fff8a9b48

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_97.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAttainedWithBounds
import Theorems.hex_19.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_sqrt_normSq
import Theorems.hex_29.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_finite_ball
import Theorems.hex_d3.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_per_injective
import Theorems.hex_08.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_shortest_vector_attains_first_minimum
import Theorems.hex_53.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_firstMinimum_le_period_norm
import Theorems.hex_4e.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_finrank_eq_two_mul
import Theorems.hex_2e.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_form_all_eq_zero
import Theorems.hex_6d.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_exists_subspace
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_85.hex_58.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_finrank_eq
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_7f.hex_ec.Thm_GroundTheory_Global_SUnit_finrank_eq
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_fe.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdaptedReduction_full_6ef686492b3f
import Theorems.hex_77.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdelicCovolumeFinite_full_a3241745ead3
import Theorems.hex_26.hex_11.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdelicLatticeDictionary_full_3f9d16ba07a2
import Theorems.hex_28.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchCovolumeBound_full_32df33147c52
import Theorems.hex_29.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchInvariant_full_27d84e563b7b
import Theorems.hex_b0.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchLatticeDiscrete_full_bd0747c1a572
import Theorems.hex_4d.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchimedeanUnitaryEquiv_full_4387e2f9e1ad
import Theorems.hex_a0.hex_18.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArithmeticCovolumeFinite_full_6e1344b1976a
import Theorems.hex_ee.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_BoundedIndexSubgroupsFinite_full_e10f9c3d2efe
import Theorems.hex_a7.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_BoundedInverseCompact_full_c074557e8935
import Theorems.hex_5b.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CoeffLatticeBasis_full_37560016a574
import Theorems.hex_2b.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ComplementExtension_full_dc1330b2e238
import Theorems.hex_eb.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ComplementForm_full_04831e67ed3f
import Theorems.hex_3c.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ComplementLattice_full_a5de2f576c85
import Theorems.hex_cc.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CongruenceUnitsFiniteIndex_full_48aa008085c7
import Theorems.hex_dd.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_DiscreteFundamentalDomain_full_17870e24ed42
import Theorems.hex_5f.hex_79.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_EigenReflectionMaps_full_eb024be5b477
import Theorems.hex_ad.hex_45.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_EigenReflection_full_9d4c6e78c06b
import Theorems.hex_3d.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_EigenspacesOrthogonal_full_7b39e6474ee3
import Theorems.hex_ee.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_GramAtData_full_b183a98ece16
import Theorems.hex_5e.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_GramDetermines_full_a4b470b572c5
import Theorems.hex_60.hex_66.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermAtPlace_full_68be993a1eb9
import Theorems.hex_1d.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HyperbolicPairTransitive_full_7758d23aeadc
import Theorems.hex_1c.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IdealClassesFinite_full_593645240fa2
import Theorems.hex_cf.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IndexLeDet_full_03c604538912
import Theorems.hex_63.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IntegerSmallAtPlaces_full_bca8be0d3dc1
import Theorems.hex_fd.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IntegralFamilyBound_full_6aeeec36b67e
import Theorems.hex_e0.hex_05.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IsotropicScaling_full_76051f94ca34
import Theorems.hex_d9.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IsotropicSplit_full_73a38aeb2598
import Theorems.hex_2d.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_KTransitive_full_de33e6e3bdaf
import Theorems.hex_4e.hex_65.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LatticeOrbitsFiniteBelow_full_5eab0ce9f2ed
import Theorems.hex_b7.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LatticeOrbitsFinite_full_f5d75ed0872e
import Theorems.hex_a5.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LatticePointsBelowFinite_full_31717c358f61
import Theorems.hex_73.hex_38.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LenCauchySchwarz_full_d9ccc21c8c48
import Theorems.hex_b7.hex_88.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LenSq_full_b6632b23f908
import Theorems.hex_39.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineCoeffsFG_full_f75024dde89b
import Theorems.hex_ef.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineIndexCoeffs_full_11b9570e9e38
import Theorems.hex_c0.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineIndexNeZero_full_a2954ee6234f
import Theorems.hex_16.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineNormalForm_full_5499495ebd8a
import Theorems.hex_58.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LinePairOrbitsFinite_full_1ea6830dae70
import Theorems.hex_d0.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MahlerCompactness_full_3ba298804192
import Theorems.hex_a3.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MajorantBound_full_c77741432512
import Theorems.hex_89.hex_44.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MajorantExists_full_d103051e9f22
import Theorems.hex_32.hex_90.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MajorantTransport_full_b3e05d225a9e
import Theorems.hex_fc.hex_23.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MinkowskiVolumeForm_full_514946a20e97
import Theorems.hex_e1.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ParabolicDecomposition_full_6e81167af0dd
import Theorems.hex_50.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_PhaseOnMinus_full_44c686e42e3b
import Theorems.hex_00.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ReducedBasisBound_full_b1a6fb7e49c5
import Theorems.hex_fa.hex_72.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ScalingLaw_full_a63a0e46e62c
import Theorems.hex_04.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ShortVectorIsotropic_full_9219ccf91782
import Theorems.hex_47.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ShortestVectorIndex_full_7ad39a073ea9
import Theorems.hex_d7.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_TorusEmbedding_full_0917b46e4771
import Theorems.hex_02.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_TorusIntegralHomogeneous_full_c18491f097fd
import Theorems.hex_b4.hex_01.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_TorusModulus_full_df2cc483eef2
import Theorems.hex_87.hex_23.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnfoldOrbit_full_b0f2b5bf75fd
import Theorems.hex_31.hex_27.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnfoldingIntegral_full_4641fa6e27e6
import Theorems.hex_3c.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnipotentCentral_full_447954d64b14
import Theorems.hex_fb.hex_71.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnipotentHorizontal_full_bd87c803c57b
import Theorems.hex_e3.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_VecAtNeZero_full_54bd14e8d80c
import Theorems.hex_2b.hex_88.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_VolumeFormIntComb_full_af41ef05ec04
import Theorems.hex_26.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightPos_full_746c6b2c36d4
import Theorems.hex_4b.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedIndexBound_full_125e1b6d4ef4
import Theorems.hex_6f.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedLenSmul_full_c28013818b92
import Theorems.hex_ab.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedNormSq_full_2ecfe361a9c4
import Theorems.hex_c4.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedSpaceDim_full_1ce2fcd72dee
import Theorems.hex_85.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WittPartner_full_42037d6943f7
import Theorems.hex_8e.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HermitianExtension_finrank_eq_7a942c89c61a
import Theorems.hex_be.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_AvoidMatrixLemma_full_699985b34518
import Theorems.hex_4c.hex_16.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_CuspWeightBound_full_bc3315d391dc
import Theorems.hex_fe.hex_61.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_InteriorDichotomy_full_5d45c38e8778
import Theorems.hex_43.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_LimitInEpsilon_full_5ae3fdea0343
import Theorems.hex_46.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_MeanCountBound_full_cf6977987455
import Theorems.hex_7c.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_MeanCuspWeight_full_2b89471f33ad
import Theorems.hex_34.hex_10.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_MeanLogPlus_full_5c0d85015300
import Theorems.hex_9d.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_MinkowskiCovolumeBound_full_9862e88ed44a
import Theorems.hex_88.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_PackingCount_full_d74f50faee17
import Theorems.hex_07.hex_28.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_ReductionSmallFirst_full_238fd02297f5
import Theorems.hex_40.hex_36.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_ReductionSmallLast_full_4a8b12787c1b
import Theorems.hex_09.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_ShortVectorsOrthogonal_full_d0fd9770f772
import Theorems.hex_f5.hex_55.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_TailBound_full_e0bfe1baca07
import Theorems.hex_e2.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_TelescopeMetric_full_6a6e9cf5765a
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
namespace GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Type) [Fintype Ψ] (j j' n g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (R : RiemLat E g Λ) (σ : Ψ → (𝓞 E →+* ℂ)) (vr : ℝ), IsCMFam σ → R.HasSig σ j j' → 1 ≤ j' → 0 < vr → (∃ a : Fin (Module.finrank ℚ E) → 𝓞 E, LinearIndependent ℚ (fun i => (a i : E)) ∧ ∀ i (s : E →+* ℂ), ‖s (a i)‖ ≤ vr) → 0 < R.lam1 ∧ (∃ x, x ≠ 0 ∧ Real.sqrt (R.normSq x) = R.lam1) ∧ (∀ x y, Real.sqrt (R.normSq x) < vr ^ (-(1 / 2 : ℝ)) → Real.sqrt (R.normSq y) < vr ^ (-(1 / 2 : ℝ)) → ∀ a : 𝓞 E, R.form (a • x) y = 0) ∧ ∀ t : ℝ, R.lam1 < t → t ≤ vr ^ (-(1 / 2 : ℝ)) → {x : Λ | x ≠ 0 ∧ Real.sqrt (R.normSq x) < t}.Finite ∧ (({x : Λ | x ≠ 0 ∧ Real.sqrt (R.normSq x) < t}.ncard : ℝ)) ≤ (3 * t / R.lam1) ^ (2 * Fintype.card Ψ * j') := by
  intro E _ _ _ Ψ _ j j' n g Λ _ _ R σ vr hσ hs hj hvr ⟨a, hli, hb⟩
  have hΨ : Nonempty Ψ := by
    have h1 := finrank_eq_two_mul hσ
    have h2 : 0 < Module.finrank ℚ E := Module.finrank_pos
    exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨τ₀⟩ := id hΨ
  have hg : g ≠ 0 := by
    rintro rfl
    have h1 := (hs τ₀).1
    rw [Module.finrank_zero_of_subsingleton] at h1
    omega
  have hv₀ : ∃ v₀ : Λ, v₀ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    haveI : Subsingleton Λ := ⟨fun x y => by rw [hcon x, hcon y]⟩
    have h1 := R.rank
    rw [Module.finrank_zero_of_subsingleton] at h1
    omega
  obtain ⟨v₀, hv₀⟩ := hv₀
  obtain ⟨hpos, x₀, hx₀, hx₀'⟩ := shortest_vector_attains_first_minimum R hv₀
  have horth : ∀ x y, Real.sqrt (R.normSq x) < vr ^ (-(1 / 2 : ℝ)) → Real.sqrt (R.normSq y) < vr ^ (-(1 / 2 : ℝ)) →
      ∀ a : 𝓞 E, R.form (a • x) y = 0 := by
    intro x y hx hy c
    rw [sqrt_normSq] at hx hy
    exact form_all_eq_zero R hvr a hli hb hx hy c
  refine ⟨hpos, ⟨x₀, hx₀, by rw [sqrt_normSq, hx₀']⟩, horth, ?_⟩
  intro t ht ht'
  have hfin : {x : Λ | x ≠ 0 ∧ Real.sqrt (R.normSq x) < t}.Finite := by
    refine (finite_ball R t).subset ?_
    rintro x ⟨_, hx⟩
    rw [sqrt_normSq] at hx
    exact hx
  refine ⟨hfin, ?_⟩
  obtain ⟨W, hW, hWf, hmem⟩ := exists_subspace R hσ hs hfin
    (fun x hx y hy c => horth x y (hx.2.trans_le ht') (hy.2.trans_le ht') c)
  have hshort : per R x₀ ∈ W := hmem x₀ ⟨hx₀, by rw [sqrt_normSq, hx₀']; exact ht⟩
  have hne : per R x₀ ≠ 0 := fun h => hx₀ (per_injective R (by rw [h, map_zero]))
  have hone : 1 ≤ Module.finrank ℝ W := by
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro h
    rw [h] at hshort
    exact hne ((Submodule.mem_bot ℝ).mp hshort)
  have hp := (GroundTheory.Heights₂.Heights.LowerBound.PackingCount.full (Tan R) (Set.range (per R)) W R.lam1 t
    (Module.finrank ℝ W) {
      zero_mem := ⟨0, map_zero _⟩
      sub_mem := by
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
        exact ⟨x - y, map_sub _ _ _⟩
      lam_pos := hpos
      lam_le_norm := by
        rintro _ ⟨x, rfl⟩ hx
        exact firstMinimum_le_period_norm R fun h => hx (by rw [h, map_zero])
      finrank_eq := rfl
      one_le_a := hone
      short_mem := by
        rintro _ ⟨x, rfl⟩ hx
        by_cases h0 : x = 0
        · rw [h0, map_zero]
          exact W.zero_mem
        · exact hmem x ⟨h0, by rw [sqrt_normSq]; exact hx⟩
      lam_le_r := ht.le }).2
  have himg : {v | v ∈ Set.range (per R) ∧ v ≠ 0 ∧ ‖v‖ < t} =
      per R '' {x : Λ | x ≠ 0 ∧ Real.sqrt (R.normSq x) < t} := by
    ext v
    constructor
    · rintro ⟨⟨x, rfl⟩, h0, h1⟩
      exact ⟨x, ⟨fun h => h0 (by rw [h, map_zero]), by rw [sqrt_normSq]; exact h1⟩, rfl⟩
    · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
      rw [sqrt_normSq] at h1
      exact ⟨⟨x, rfl⟩, fun h => h0 (per_injective R (by rw [h, map_zero])), h1⟩
  rw [himg, Set.ncard_image_of_injective _ (per_injective R)] at hp
  refine hp.trans (pow_le_pow_right₀ ?_ hW)
  rw [one_le_div hpos]
  linarith
end GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
