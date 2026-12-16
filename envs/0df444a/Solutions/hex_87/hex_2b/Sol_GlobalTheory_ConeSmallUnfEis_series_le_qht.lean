-- Prove2me | solution 1 for GlobalTheory.ConeSmallUnfEis.series_le_qht
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:22:14.307552+00:00
-- url     : https://prove2.me/submissions/a450e3bd-794e-424b-b05e-0787725b418b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_21.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecayStatement
import Definitions.hex_50.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinAtMinusRhoStatement
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConeRepresentatives
import Definitions.hex_9c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesRationalInvariant
import Definitions.hex_76.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesMeasurable
import Definitions.hex_11.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataIntegralIdentity
import Theorems.hex_46.hex_fc.Thm_GlobalTheory_ConeSmallUnfEis_tsum_ofReal_rpow_le
import Theorems.hex_74.hex_e6.Thm_GlobalTheory_ConeSmallUnfEis_rpow_le_add
import Theorems.hex_2c.hex_18.Thm_GlobalTheory_ConeSmallUnfEis_hasSum_eis
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_1e.hex_1c.Thm_GlobalTheory_ConeSmall_eis_rat_left_invariant
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_84.hex_66.Thm_GlobalTheory_EisRestrictInf_key
import Theorems.hex_9a.hex_83.Thm_GlobalTheory_Eis_rpow_le_add
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_ThKOrthVInt_norm_le_qht_of_le_ht
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallUnfEis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ConeSmallUnfEis
theorem _root_.solution {K : Subgroup (UA σ J)} {x : Fin n → E} {hf : UA σ J → ℝ} (hiw : GlobalTheory.ConeSmall.IsIwaHt K x hf)
    (hpos : ∀ g, 0 < hf g) {Eis : ℂ → UA σ J → ℂ} (hE : GlobalTheory.ConeSmall.IsEisSer K x Eis)
    (hloc : ∀ s₀ : ℂ, ∃ (k : ℕ) (U : Set ℂ) (Hol : ℂ → UA σ J → ℂ) (C : ℝ) (N : ℕ), U ∈ 𝓝 s₀ ∧
      (∀ s ∈ U, s ≠ s₀ → ∀ g, Hol s g = (s - s₀) ^ k * Eis s g) ∧ ∀ s ∈ U, ∀ g, ‖Hol s g‖ ≤ C * (ht g : ℝ) ^ N)
    {T : Set (UA σ J)} (hT : GlobalTheory.ConeSmallCT.IsReps T x) {r : ℝ} (hr : ((n : ℝ) - 1) / 2 < r) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ g, ∑' t : T, ENNReal.ofReal (hf (t.1 * g) ^ (r + ((n : ℝ) - 1) / 2)) ≤
      ENNReal.ofReal (C * (qht g : ℝ) ^ N) := by
  obtain ⟨k, U, Hol, C, N, hU, hH, hb⟩ := hloc (r : ℂ)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  set ε : ℝ := min (δ / 2) ((r - ((n : ℝ) - 1) / 2) / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ δ / 2 := min_le_left _ _
  have hε2 : ε ≤ (r - ((n : ℝ) - 1) / 2) / 2 := min_le_right _ _
  have key : ∀ u : ℝ, |u - r| = ε → ∀ g, ∑' t : T, ENNReal.ofReal (hf (t.1 * g) ^ (u + ((n : ℝ) - 1) / 2)) ≤
      ENNReal.ofReal (max (C / ε ^ k) 0 * (qht g : ℝ) ^ N) := by
    intro u hu g
    have hn : ‖(u : ℂ) - (r : ℂ)‖ = ε := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hu]
    have huU : (u : ℂ) ∈ U := hδU (by rw [Metric.mem_ball, dist_eq_norm, hn]; linarith)
    have hne : (u : ℂ) ≠ r := fun h0 => by rw [h0, sub_self, norm_zero] at hn; exact hε.ne hn
    have hus : ((n : ℝ) - 1) / 2 < (u : ℂ).re := by
      rw [Complex.ofReal_re]
      have := (abs_le.1 hu.le).1
      linarith
    have hbd : ∀ y, ‖Eis u y‖ ≤ C / ε ^ k * (ht y : ℝ) ^ N := fun y => by
      have h1 := hb _ huU y
      rw [hH _ huU hne y, norm_mul, norm_pow, hn] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hε k), mul_comm]
      exact h1
    have hq := GlobalTheory.ThKOrthVInt.norm_le_qht_of_le_ht (g := Eis u)
      (fun γ hγ y => GlobalTheory.ConeSmall.eis_rat_left_invariant K x Eis hE u hus γ hγ y) hbd g
    have hs := hasSum_eis hiw hE hT hus g
    have e : (u : ℂ) + ((n : ℂ) - 1) / 2 = ((u + ((n : ℝ) - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e] at hs
    exact (tsum_ofReal_rpow_le (fun t : T => hpos (t.1 * g)) hs).trans (ENNReal.ofReal_le_ofReal hq)
  refine ⟨2 * max (C / ε ^ k) 0, N, by positivity, fun g => ?_⟩
  have h1 := key (r - ε) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]) g
  have h2 := key (r + ε) (by rw [add_sub_cancel_left, abs_of_pos hε]) g
  have h0 : 0 ≤ max (C / ε ^ k) 0 * (qht g : ℝ) ^ N := by positivity
  calc ∑' t : T, ENNReal.ofReal (hf (t.1 * g) ^ (r + ((n : ℝ) - 1) / 2))
      ≤ ∑' t : T, (ENNReal.ofReal (hf (t.1 * g) ^ (r - ε + ((n : ℝ) - 1) / 2)) +
          ENNReal.ofReal (hf (t.1 * g) ^ (r + ε + ((n : ℝ) - 1) / 2))) := by
        refine ENNReal.tsum_le_tsum fun t => ?_
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        have := rpow_le_add (r := r + ((n : ℝ) - 1) / 2) (hpos (t.1 * g)) hε.le
        convert this using 3 <;> ring
    _ ≤ ENNReal.ofReal (max (C / ε ^ k) 0 * (qht g : ℝ) ^ N) + ENNReal.ofReal (max (C / ε ^ k) 0 * (qht g : ℝ) ^ N) := by
        rw [ENNReal.tsum_add]
        exact add_le_add h1 h2
    _ = _ := by rw [← ENNReal.ofReal_add h0 h0]; congr 1; ring
end GlobalTheory.ConeSmallUnfEis
