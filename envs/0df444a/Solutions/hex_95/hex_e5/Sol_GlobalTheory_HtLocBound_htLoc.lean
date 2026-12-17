-- Prove2me | solution 1 for GlobalTheory.HtLocBound.htLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:06:08.728599+00:00
-- url     : https://prove2.me/submissions/3a1e2125-5c8c-46a5-a979-a0cd9c510284

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_67.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerOfInducedBundleGenerated
import Definitions.hex_70.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPow
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePlacesLgNeZero
import Definitions.hex_e5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMetricGeneratedSectionsBoundStatement
import Definitions.hex_76.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsMetricLowerBoundStatement
import Definitions.hex_30.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsFiniteMetricBoundStatement
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFunctionsBoundClosePoints
import Theorems.hex_c3.hex_38.Thm_GlobalTheory_HtLocBound_valAt_mul
import Theorems.hex_6c.hex_fd.Thm_GlobalTheory_HtLocBound_regAt_div
import Theorems.hex_b7.hex_48.Thm_GlobalTheory_HtLocBound_generatesAt_of_div
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_nsmul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_2f.hex_f3.Thm_GlobalTheory_Cartier_Presents_generatesAt_rat_iff
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7d.hex_08.Thm_GlobalTheory_GenericFreeness_IsBasisAway_union
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_c2.hex_8f.Thm_GlobalTheory_IsAmpleLB_exists_isGenerated_pow
import Theorems.hex_95.hex_0f.Thm_GlobalTheory_IsAnalyticGroupChart_exp_log
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_ProjVar_Var_Met_SmoothOn_mPow
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_ProjVar_Var_nef_nsmul
import Theorems.hex_99.hex_88.Thm_GlobalTheory_ProjVar_Var_pn_mul
import Theorems.hex_a7.hex_9c.Thm_GlobalTheory_ProjVar_Var_pn_nonneg
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ab.hex_ea.Thm_GlobalTheory_SS_Smoothening_Cov_union
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_a3.hex_a8.Thm_GlobalTheory_SmallInduced_valAt_mul
import Theorems.hex_0e.hex_85.Thm_GlobalTheory_StarNormBound_rat_mem
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4f.hex_61.Thm_GlobalTheory_T_adelic_metric_generated_sections_bound
import Theorems.hex_89.hex_da.Thm_GlobalTheory_T_generated_sections_finite_metric_bound
import Theorems.hex_30.hex_56.Thm_GlobalTheory_T_generated_sections_metric_lower_bound
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_9c.hex_b2.Thm_GlobalTheory_TrueGeo_Base_isEqn_eqn
import Theorems.hex_ad.hex_e5.Thm_GlobalTheory_TrueGeo_CxSt_pn_nonneg
import Theorems.hex_e0.hex_bb.Thm_GlobalTheory_TrueGeo_InducedGen_exists_isGenerated_pow
import Theorems.hex_24.hex_4d.Thm_GlobalTheory_TrueGeo_InducedPow_induced_pow
import Theorems.hex_c6.hex_f9.Thm_GlobalTheory_TrueGeo_OfModel_valAt_mul
import Theorems.hex_91.hex_c9.Thm_GlobalTheory_TrueGeo_ProjTest_isEqn_eqn
import Theorems.hex_17.hex_ae.Thm_GlobalTheory_TrueGeo_Res_valAt_mul
import Theorems.hex_3f.hex_07.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_mul
import Theorems.hex_34.hex_b1.Thm_GlobalTheory_TrueGeo_finite_places_lg_ne_zero
import Theorems.hex_26.hex_83.Thm_GlobalTheory_TrueGeo_isEqn_eqn
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_22.hex_2b.Thm_GlobalTheory_VolBasic_Eff_nsmul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_bd.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_nsmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_b1.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_add
import Theorems.hex_0a.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_log
import Theorems.hex_0d.hex_88.Thm_ReciprocityTheory_Gal_mem_riemannRochSpace_iff_regularAt_everywhere
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtLocBound
namespace GlobalTheory.HtLocBound
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y), Y.ample A.D →
  (∃ (M : Model Y) (L : GlobalTheory.HermLB M.p) (q : ℕ+), A.Induced M L q 0) → (∀ σ, C.mSmooth Y σ A.D (A.m σ)) →
  ∃ (N : ℕ) (f : Fin N → Y.Fn), (∃ U : Y.X.Opens, (U : Set Y.X).Nonempty ∧ ∀ x ∈ U, ∀ i, RegAt x (f i)) ∧
    ∀ (a : ℝ) (b : HeightOneSpectrum (𝓞 F) → ℝ), (Function.support b).Finite →
      ∃ K : ℝ, ∀ x : Y.X, IsClosed ({x} : Set Y.X) → (∀ i, RegAt x (f i)) →
        (∀ (σ : F →+* ℂ) (z : Pts Y σ), under z = x → ∀ i, ‖ratVal (f i) z‖ ≤ a) →
        (∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : AlgPt Y), below y.1 = x → ∀ i,
          e.w (valAt y.1 (f i)) ≤ Real.exp (b v)) →
        A.ht x ≤ K := by
  intro F _ _ C Y A hA ⟨M, L, q, hI⟩ hsm
  obtain ⟨m, hm, hg⟩ := InducedGen.exists_isGenerated_pow F C Y A M L q 0 hI hA
  have hI' := InducedPow.induced_pow F C Y A M L q ⟨m, hm⟩ 0 hI
  generalize hk : q * ⟨m, hm⟩ = k at hI'
  obtain ⟨-, r, hr, -, -⟩ := id hI'
  obtain ⟨N, σ, hσ⟩ := hg
  have hgen : ∀ x : Y.X, ∃ i, ((k : ℕ) • A.D).GeneratesAt x (hr.rat (σ i)) := fun x => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hσ.ge (Set.mem_univ x))
    exact ⟨i, (hr.generatesAt_rat_iff _).2 hi⟩
  obtain ⟨i₀, hi₀⟩ := hgen (genericPoint Y.X)
  let s : Fin (N + 1) → Y.Fn := Fin.cons (hr.rat (σ i₀)) fun i => hr.rat (σ i)
  have hsH : ∀ i, s i ∈ Y.H0 ((k : ℕ) • A.D) := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i <;> exact Var.mem_riemannRochSpace_iff_regularAt_everywhere.2 (CartierDiv.mem_sections.1 (hr.rat_mem _))
  have hsgen : ∀ x : Y.X, ∃ i, ((k : ℕ) • A.D).GeneratesAt x (s i) := fun x =>
    have ⟨i, hi⟩ := hgen x; ⟨i.succ, hi⟩
  have hne : s 0 ≠ 0 := hi₀.ne_zero
  refine ⟨N + 1, fun i => s i / s 0, ⟨Out.nonzeroLocus (σ i₀), ⟨genericPoint Y.X, (hr.generatesAt_rat_iff _).1 hi₀⟩,
    fun x hx i => regAt_div (Var.mem_riemannRochSpace_iff_regularAt_everywhere.1 (hsH i) x) ((hr.generatesAt_rat_iff _).2 hx)⟩, ?_⟩
  intro a b hb
  choose c hc hcz using fun τ : F →+* ℂ => GlobalTheory.T.generated_sections_metric_lower_bound F C Y A.D τ (A.m τ) (hsm τ) k (N + 1) s hsH hsgen
  obtain ⟨d, hd, hdy⟩ := GlobalTheory.T.generated_sections_finite_metric_bound F C Y A M _ k hI' (N + 1) s hsH hsgen
  refine ⟨(∑ τ : F →+* ℂ, (Real.log ((a ^ 2 + 1) / c τ) / 2 + (k : ℕ) * (A.n : ℕ) * A.ci (InfinitePlace.mk τ)) +
    ∑ᶠ v, (d v + b v)) / ((k : ℕ) * (A.n : ℕ) * (Module.finrank ℚ F : ℝ)), fun x hx hreg harch hfin => ?_⟩
  have hgx : ((k : ℕ) • A.D).GeneratesAt x (s 0) := by
    obtain ⟨j, hj⟩ := hsgen x
    exact generatesAt_of_div (Var.mem_riemannRochSpace_iff_regularAt_everywhere.1 (hsH 0) x) hj (hreg j) hne
  refine GlobalTheory.T.adelic_metric_generated_sections_bound F C Y A k x hx (fun y _ => finite_places_lg_ne_zero F C Y A M _ k 0 hI' y) (s 0) hgx
    (fun τ => Real.log ((a ^ 2 + 1) / c τ) / 2) (fun v => d v + b v)
    ((hd.union hb).subset (Function.support_add _ _)) ?_ ?_
  · intro τ z hz
    obtain ⟨j, hj⟩ := hcz τ z
    have e1 : s j = s j / s 0 * s 0 := (div_mul_cancel₀ _ hne).symm
    have hreg' : RegAt (under z) (s j / s 0) := hz ▸ hreg j
    have hpn := C.pn_mul Y τ _ (C.mPow Y τ A.D (k : ℕ) (A.m τ)) (s j / s 0) (s 0) z hreg'
      (Var.mem_riemannRochSpace_iff_regularAt_everywhere.1 (hsH 0) _)
    rw [← e1] at hpn
    rw [hpn] at hj
    have ha := harch τ z hz j
    have hp0 := C.pn_nonneg Y τ _ (C.mPow Y τ A.D (k : ℕ) (A.m τ)) (C.cx Y τ (s 0)) z
    have hn := norm_nonneg (ratVal (s j / s 0) z)
    have hc0 := hc τ
    have hex : Real.exp (-(2 * (Real.log ((a ^ 2 + 1) / c τ) / 2))) = c τ / (a ^ 2 + 1) := by
      rw [show -(2 * (Real.log ((a ^ 2 + 1) / c τ) / 2)) = -Real.log ((a ^ 2 + 1) / c τ) by ring,
        Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [hex, div_le_iff₀ (by positivity)]
    have h2 : ‖ratVal (s j / s 0) z‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hn ha 2
    nlinarith [mul_le_mul_of_nonneg_right h2 hp0]
  · intro v e y hy
    obtain ⟨j, hj⟩ := hdy v e y
    rw [hy] at hj
    have hg0 : RegAt x (s 0 * (eqn A.D x : Y.Fn) ^ (k : ℕ)) := by
      have h1 := ((Base.isEqn_eqn A.D x).nsmul (k : ℕ)).regularAt_iff.1 (Var.mem_riemannRochSpace_iff_regularAt_everywhere.1 (hsH 0) x)
      rwa [Units.val_pow_eq_pow_val] at h1
    have e1 : s j * (eqn A.D x : Y.Fn) ^ (k : ℕ) = s j / s 0 * (s 0 * (eqn A.D x : Y.Fn) ^ (k : ℕ)) := by
      field_simp
    rw [e1, valAt_mul y.1 (hy ▸ hreg j) (hy ▸ hg0), map_mul] at hj
    have hw := hfin v e y hy j
    have hW := e.w.nonneg (valAt y.1 (s 0 * (eqn A.D x : Y.Fn) ^ (k : ℕ)))
    have hE := Real.exp_pos ((k : ℕ) * A.lg v e y)
    have hb0 := Real.exp_pos (b v)
    have h2 : Real.exp (-d v) ≤ Real.exp (b v) * (e.w (valAt y.1 (s 0 * (eqn A.D x : Y.Fn) ^ (k : ℕ))) *
        Real.exp ((k : ℕ) * A.lg v e y)) := by
      refine hj.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hw (by positivity)
    rw [neg_add, Real.exp_add, Real.exp_neg (b v), mul_inv_le_iff₀ hb0]
    linarith
end GlobalTheory.HtLocBound
