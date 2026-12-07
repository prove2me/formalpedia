-- Prove2me | solution 1 for GlobalTheory.LieIndex.norm_of_map_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:21.451286+00:00
-- url     : https://prove2.me/submissions/e8eab4f1-c794-48d5-a7d4-8c6a7a41f462

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_c8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingValuationNorm
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_e4.hex_dc.Thm_GlobalTheory_CompHt_IsHTFrameCp_mem
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_2b.hex_07.Thm_GlobalTheory_Ex_OneGen_ThG_smul
import Theorems.hex_9b.hex_ec.Thm_GlobalTheory_FamGerm_Pt1_Transl_smul
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_80.hex_fd.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RamifiedPlacesSplitEigen_IsDetSection_smul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_18.hex_1a.Thm_GlobalTheory_PadicComplexHost_mem_iff_norm
import Theorems.hex_be.hex_76.Thm_GlobalTheory_PrimeEmbedding_valuation_eq_exp
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_8a.hex_f1.Thm_GlobalTheory_SegreCoord_Loc_smul
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_1b.hex_25.Thm_GlobalTheory_UT_CoefVal_HV_smul
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_UnivBasisMove_Rel_smul
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_ZH_SecValue_ValM_smul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.FlatCM
open GlobalTheory GlobalTheory.LieIndex
namespace GlobalTheory.LieIndex
theorem _root_.solution {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {𝔭 : HeightOneSpectrum (𝓞 K)}
    {i : K →+* ℂ_[ℓ]} (he : 0 < Formalism.BasicNotions.vAdd 𝔭 (ℓ : K))
    (hi : ∀ z : K, z ≠ 0 → ‖i z‖ = (ℓ : ℝ) ^ (-((Formalism.BasicNotions.vAdd 𝔭 z : ℝ) / (Formalism.BasicNotions.vAdd 𝔭 (ℓ : K) : ℝ))))
    {j : 𝓞 K →+* 𝓞_ℂ_[ℓ]} (hj : ∀ a, algebraMap 𝓞_ℂ_[ℓ] ℂ_[ℓ] (j a) = i a) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    {d : 𝓞_ℂ_[ℓ]} (h : I.map j = Ideal.span {d}) :
    ‖algebraMap 𝓞_ℂ_[ℓ] ℂ_[ℓ] d‖ =
      (ℓ : ℝ) ^ (-((multiplicity 𝔭.asIdeal I : ℝ) / (Formalism.BasicNotions.vAdd 𝔭 (ℓ : K) : ℝ))) := by
  have hℓ : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  have he' : (0 : ℝ) < Formalism.BasicNotions.vAdd 𝔭 (ℓ : K) := by exact_mod_cast he
  have hO : ∀ c : 𝓞_ℂ_[ℓ], ‖algebraMap 𝓞_ℂ_[ℓ] ℂ_[ℓ] c‖ ≤ 1 := fun c => (GlobalTheory.PadicComplexHost.mem_iff_norm _ _).1 c.2
  have hv : ∀ (z : 𝓞 K) (n : ℕ), z ≠ 0 → (z ∈ 𝔭.asIdeal ^ n ↔ (n : ℤ) ≤ Formalism.BasicNotions.vAdd 𝔭 (z : K)) := fun z n hz => by
    rw [← 𝔭.intValuation_le_pow_iff_mem, ← 𝔭.valuation_of_algebraMap (K := K),
      GlobalTheory.PrimeEmbedding.valuation_eq_exp 𝔭 (z := algebraMap (𝓞 K) K z) (RingOfIntegers.coe_ne_zero_iff.2 hz),
      WithZero.exp_le_exp, neg_le_neg_iff]
  have hfin : FiniteMultiplicity 𝔭.asIdeal I :=
    FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact 𝔭.isPrime.ne_top) hI
  refine le_antisymm ?_ ?_
  · have hd : d ∈ Submodule.span 𝓞_ℂ_[ℓ] (j '' I) := h.ge (Ideal.mem_span_singleton_self d)
    clear h
    induction hd using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      by_cases h0 : z = 0
      · rw [h0, map_zero, map_zero, norm_zero]
        positivity
      rw [hj, hi _ (RingOfIntegers.coe_ne_zero_iff.2 h0)]
      refine Real.rpow_le_rpow_of_exponent_le hℓ.le (neg_le_neg (div_le_div_of_nonneg_right ?_ he'.le))
      exact_mod_cast (hv z _ h0).1 (Ideal.le_of_dvd (pow_multiplicity_dvd _ _) hz)
    | zero =>
      rw [map_zero, norm_zero]
      positivity
    | add x y _ _ hx hy =>
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hO c)).trans hx
  · obtain ⟨z, hz, hz'⟩ := SetLike.not_le_iff_exists.1 fun hle =>
      hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) (Ideal.dvd_iff_le.2 hle)
    have h0 : z ≠ 0 := fun e => hz' (e ▸ zero_mem _)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (h.le (Ideal.mem_map_of_mem j hz))
    have h1 : ‖i z‖ ≤ ‖algebraMap 𝓞_ℂ_[ℓ] ℂ_[ℓ] d‖ := by
      rw [← hj, ← hc, map_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hO c)
    refine le_trans ?_ h1
    rw [hi _ (RingOfIntegers.coe_ne_zero_iff.2 h0)]
    refine Real.rpow_le_rpow_of_exponent_le hℓ.le (neg_le_neg (div_le_div_of_nonneg_right ?_ he'.le))
    have := (hv z _ h0).not.1 hz'
    exact_mod_cast (by omega : Formalism.BasicNotions.vAdd 𝔭 (z : K) ≤ (multiplicity 𝔭.asIdeal I : ℤ))
end GlobalTheory.LieIndex
