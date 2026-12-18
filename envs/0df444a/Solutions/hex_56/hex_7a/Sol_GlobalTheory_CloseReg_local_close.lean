-- Prove2me | solution 1 for GlobalTheory.CloseReg.local_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:56:43.429732+00:00
-- url     : https://prove2.me/submissions/641c279b-f6f0-4463-922b-2a684a4c664a

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogPowerSqrtLeCubeRootStatement
import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerBallIntegralBoundStatement
import Definitions.hex_0a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartCompactCoverBoundsStatement
import Definitions.hex_df.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosenessStatement
import Theorems.hex_27.hex_80.Thm_GlobalTheory_CloseReg_geom
import Theorems.hex_d3.hex_47.Thm_GlobalTheory_CloseReg_avg
import Theorems.hex_c0.hex_96.Thm_GlobalTheory_CloseReg_exists_pos_le
import Theorems.hex_47.hex_d5.Thm_GlobalTheory_CloseReg_exp_half_log_mul
import Theorems.hex_50.hex_95.Thm_GlobalTheory_CloseReg_exp_neg_half_log
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_46.hex_f4.Thm_GlobalTheory_CoverCharts_exists_pos_le
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_9b.hex_2f.Thm_GlobalTheory_HodgeDomain_BdData_exp_le_r
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4c.hex_31.Thm_GlobalTheory_Mean4O_Setup_Core_exp_le_r
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_7a.hex_53.Thm_GlobalTheory_ThetaSpan_exists_pos_le
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_b1.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_add
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MeasureTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.CxPts GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.CloseReg
namespace GlobalTheory.CloseReg
theorem _root_.solution (hK : KernelSt) {D : D7} (O : Setup D) (x : ToroidalCompactificationData O.s) (P : PolOf x O.Φ) (h : O.CoreWith x P)
    (Cg μ : ℝ) (hCg : 0 ≤ Cg) (hμ : 0 ≤ μ)
    (hgr : ∀ c σ τ i (ch : AlgChart (O.var c).str σ (O.var c).dim), ∀ y ∈ ch.e.source, y ∈ offBd O.Φ c σ →
      DifferentiableAt ℝ (psi O x c σ τ i ∘ ch.e.symm) (ch.e y) ∧ ∀ ξ : V (O.var c).dim,
        |fderiv ℝ (psi O x c σ τ i ∘ ch.e.symm) (ch.e y) ξ| ≤
          Cg * O.met.r c σ y ^ μ * Real.exp (O.met.r c σ y / 2) * √(P.om c σ ch y ξ.ofLp))
    (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) :
    ∃ A B t₁ : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ τ (i : Fin O.N), ∀ y ∈ offBd O.Φ c σ,
      O.met.r c σ y ≤ Real.log (1 / t) →
      rho (P.om c σ) (P.exph c σ) (psi O x c σ τ i) y t - psi O x c σ τ i y ≤
        A * (Real.log (1 / t) + B) ^ μ * t ^ ((1 : ℝ) / 2) := by
  obtain ⟨n, ch, Kc, κ, B, hκ, hB, hKc, hcov, hball⟩ := geom D O x P h c σ
  have hka : IsKaehlerForm (AnRead.all (O.var c).str σ (O.var c).dim) (P.om c σ) := P.om_kaehler c σ
  have hE := P.exph_is c σ
  choose Ck tk hCk htk hker using fun j => hK _ _ _ _ _ (P.om c σ) (P.exph c σ) hka hE (ch j) (Kc j) (hKc j).1 (hKc j).2
  have hcore : O.Core := ⟨x, P, h⟩
  obtain ⟨vol, hvol⟩ : ∃ v : ℝ, v = (volume (Metric.ball (0 : V (O.var c).dim) 1)).toReal := ⟨_, rfl⟩
  have hvol0 : 0 ≤ vol := hvol ▸ ENNReal.toReal_nonneg
  obtain ⟨Aj, hAj⟩ : ∃ Aj : Fin n → ℝ, Aj = fun j => Ck j * vol * Ck j ^ (2 * (O.var c).dim) * Ck j := ⟨_, rfl⟩
  have hAj0 : ∀ j, 0 ≤ Aj j := fun j => by have := hCk j; rw [hAj]; positivity
  have hAs : ∀ j, Aj j ≤ ∑ j, Aj j := fun j =>
    Finset.single_le_sum (f := Aj) (fun j _ => hAj0 j) (Finset.mem_univ j)
  have hAs0 : 0 ≤ ∑ j, Aj j := Finset.sum_nonneg fun j _ => hAj0 j
  obtain ⟨t₁, ht₁, ht₁le⟩ := exists_pos_le (fun j => min (tk j) ((κ / Ck j) ^ 2))
    (fun j => lt_min (htk j) (by have := hCk j; positivity))
  refine ⟨(∑ j, Aj j) * Cg * Real.exp (B / 2) * √B, B, t₁, by positivity, hB, ht₁, fun t ht htt τ i y hy hry => ?_⟩
  obtain ⟨j, hyj, hyK⟩ := hcov y
  have htj : t ≤ tk j := htt.trans ((ht₁le j).trans (min_le_left _ _))
  obtain ⟨hbsub, -, hkerj⟩ := hker j y hyj hyK t ht htj
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log (1 / t) := ⟨_, rfl⟩
  rw [← hℓ] at hry ⊢
  have hre : Real.exp 1 ≤ O.met.r c σ y := hcore.exp_le_r c σ y
  have hℓ0 : 0 ≤ ℓ := le_trans (by positivity) (hre.trans hry)

  have hrad : Ck j * t ≤ κ * Real.exp (-(O.met.r c σ y / 2)) := by
    have h1 : t ≤ (κ / Ck j) ^ 2 := htt.trans ((ht₁le j).trans (min_le_right _ _))
    have hC := hCk j
    have h2 : √t ≤ κ / Ck j := by
      rw [← Real.sqrt_sq (div_pos hκ hC).le]; exact Real.sqrt_le_sqrt h1
    have h3 : Real.exp (-(ℓ / 2)) = √t := hℓ ▸ exp_neg_half_log ht
    have h4 : Real.exp (-(ℓ / 2)) ≤ Real.exp (-(O.met.r c σ y / 2)) := Real.exp_le_exp.2 (by linarith)
    have h5 : t = √t * √t := (Real.mul_self_sqrt ht.le).symm
    have h6 : Ck j * √t ≤ κ := by rwa [le_div_iff₀ hC, mul_comm] at h2
    have h7 : 0 ≤ √t := Real.sqrt_nonneg t
    calc Ck j * t = (Ck j * √t) * √t := by rw [mul_assoc, ← h5]
      _ ≤ κ * √t := mul_le_mul_of_nonneg_right h6 h7
      _ = κ * Real.exp (-(ℓ / 2)) := by rw [h3]
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hκ.le
  have hpow0 : 0 ≤ (ℓ + B) ^ μ := Real.rpow_nonneg (by linarith) _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Cg * (ℓ + B) ^ μ * Real.exp ((ℓ + B) / 2) * √B := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hder : ∀ w ∈ Metric.ball ((ch j).e y) (Ck j * t), DifferentiableAt ℝ (psi O x c σ τ i ∘ (ch j).e.symm) w ∧
      ‖fderiv ℝ (psi O x c σ τ i ∘ (ch j).e.symm) w‖ ≤ M := by
    intro w hw
    obtain ⟨hwT, hwoff, hwr, hwom⟩ := hball j y hyj hyK hy w (Metric.ball_subset_ball hrad hw)
    have hzs : (ch j).e.symm w ∈ (ch j).e.source := (ch j).e.map_target hwT
    have hzw : (ch j).e ((ch j).e.symm w) = w := (ch j).e.right_inv hwT
    obtain ⟨hd1, hd2⟩ := hgr c σ τ i (ch j) _ hzs hwoff
    rw [hzw] at hd1 hd2
    refine ⟨hd1, ContinuousLinearMap.opNorm_le_bound _ hM0 fun ξ => ?_⟩
    obtain ⟨rz, hrz⟩ : ∃ rz, rz = O.met.r c σ ((ch j).e.symm w) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = P.om c σ (ch j) ((ch j).e.symm w) ξ.ofLp := ⟨_, rfl⟩
    have hd3 := hd2 ξ
    rw [← hrz, ← hq] at hd3
    have hq' := hwom ξ
    rw [← hq] at hq'
    rw [← hrz] at hwr
    have hrz1 : Real.exp 1 ≤ rz := hrz ▸ hcore.exp_le_r c σ _
    have hrz0 : 0 ≤ rz := le_trans (by positivity) hrz1
    have hrz' : rz ≤ ℓ + B := by linarith
    have hp1 : rz ^ μ ≤ (ℓ + B) ^ μ := Real.rpow_le_rpow hrz0 hrz' hμ
    have hp2 : Real.exp (rz / 2) ≤ Real.exp ((ℓ + B) / 2) := Real.exp_le_exp.2 (by linarith)
    have hp3 : √q ≤ √B * ‖ξ‖ := by
      rw [← Real.sqrt_sq (norm_nonneg ξ), ← Real.sqrt_mul hB]
      exact Real.sqrt_le_sqrt hq'
    have hp4 : 0 ≤ rz ^ μ := Real.rpow_nonneg hrz0 _
    rw [Real.norm_eq_abs]
    refine hd3.trans ?_
    have hp5 : Cg * rz ^ μ ≤ Cg * (ℓ + B) ^ μ := mul_le_mul_of_nonneg_left hp1 hCg
    have hp6 : Cg * rz ^ μ * Real.exp (rz / 2) ≤ Cg * (ℓ + B) ^ μ * Real.exp ((ℓ + B) / 2) :=
      mul_le_mul hp5 hp2 (Real.exp_pos _).le (by positivity)
    have hp7 := mul_le_mul hp6 hp3 (Real.sqrt_nonneg _) (by positivity)
    refine hp7.trans_eq ?_
    rw [hM]; ring
  have key := avg _ _ _ _ _ (P.om c σ) (P.exph c σ) (ch j) (psi O x c σ τ i) y t (Ck j) M hka hE hyj ht (hCk j) hM0
    hbsub hkerj hder
  have e1 : Ck j * (volume (Metric.ball (0 : V (O.var c).dim) 1)).toReal * Ck j ^ (2 * (O.var c).dim) * Ck j * M * t =
      Aj j * M * t := by rw [hAj, hvol]
  have e2 : Real.exp ((ℓ + B) / 2) * t = Real.exp (B / 2) * t ^ ((1 : ℝ) / 2) := by
    rw [← exp_half_log_mul ht, ← hℓ, show (ℓ + B) / 2 = ℓ / 2 + B / 2 by ring, Real.exp_add]; ring
  have hMt : 0 ≤ M * t := mul_nonneg hM0 ht.le
  have e3 : (∑ j, Aj j) * M * t = (∑ j, Aj j) * Cg * (ℓ + B) ^ μ * √B * (Real.exp ((ℓ + B) / 2) * t) := by
    rw [hM]; ring
  calc _ ≤ Aj j * M * t := key.trans_eq e1
    _ ≤ (∑ j, Aj j) * M * t := by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (hAs j) hMt
    _ = _ := by rw [e3, e2]; ring
end GlobalTheory.CloseReg
