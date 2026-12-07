-- Prove2me | solution 2 for GlobalTheory.LieSlopeProof.line_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:23:27.056474+00:00
-- url     : https://prove2.me/submissions/8f96727a-b6f2-4ff7-bbeb-2bd2d951590c

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_dd.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AverageEmbeddingsFieldExtensionStatement
import Definitions.hex_04.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetBoundLogAverageLeStatement
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeBaseChangeLineDegreeStatement
import Definitions.hex_63.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineDegreeLowerBoundStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_13.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumRangeCastId
import Theorems.hex_97.hex_af.Thm_GlobalTheory_LieSlopeProof_sum_range_cast_id
import Theorems.hex_a0.hex_35.Thm_GlobalTheory_LieSlopeProof_cJ_nonneg
import Theorems.hex_c1.hex_bc.Thm_GlobalTheory_LieSlopeProof_jetBd_pos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_LamCM_Dx_lastL_apply
import Theorems.hex_50.hex_f2.Thm_Formalism_L2_LamCM_Dx_snocL_castSucc
import Theorems.hex_a3.hex_06.Thm_Formalism_L2_LamCM_Dx_snocL_last
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_d7.hex_9a.Thm_GlobalTheory_T_average_embeddings_field_extension
import Theorems.hex_e8.hex_90.Thm_GlobalTheory_T_jet_bound_log_average_le
import Theorems.hex_d0.hex_67.Thm_GlobalTheory_T_jet_slope_degree_inequality
import Theorems.hex_13.hex_00.Thm_GlobalTheory_T_lattice_base_change_line_degree
import Theorems.hex_d3.hex_18.Thm_GlobalTheory_T_log_height_bound_from_inequality
import Theorems.hex_9d.hex_84.Thm_GlobalTheory_T_semi_fibration_lie_lattice_full
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.LamCM.Dx.lastL_apply
attribute [local simp] Formalism.L2.LamCM.Dx.snocL_castSucc
attribute [local simp] Formalism.L2.LamCM.Dx.snocL_last
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LieSlopeProof
namespace GlobalTheory.LieSlopeProof
theorem _root_.solution (hM : GlobalTheory.Published.MatrixLemma) (hJ : SecJets4) (g' : ℕ) : ∃ C : ℝ,
    ∀ (K : Type) [Field K] [NumberField K] (F : SemiFib K), F.P₀.g = g' → 0 < F.P₀.g → ∀ h, F.IsHerm h →
    ∀ (K' : Type) [Field K'] [NumberField K'] [Algebra K K'] (h' : HermFam K' (Fin F.P₀.g → K'))
      (x : Fin F.P₀.g → K'), IsBC h h' → x ≠ 0 →
      deg h' (lineLat (latBC K' F.lieLat) x) ≤ Real.log (2 + max (F.falt h) 0) + C := by
  obtain ⟨C, hC⟩ := GlobalTheory.T.log_height_bound_from_inequality g' (cJ g') (cJ_nonneg g')
  refine ⟨C, ?_⟩
  intro K _ _ F hg hgpos h hh K' _ _ _ h' x hbc hx
  subst hg
  obtain ⟨hfull, -, -, hρex⟩ := GlobalTheory.T.semi_fibration_lie_lattice_full K F
  obtain ⟨ρ, hρ, hρpos⟩ := hρex hgpos
  have hMat := hM K F h ρ hh hρ
  set H := max (F.falt h) 0 with hH
  have hH0 : 0 ≤ H := le_max_right _ _
  have hlg : 0 ≤ Real.log (F.P₀.g.factorial : ℝ) := Real.log_natCast_nonneg _
  have hMat' : (∑ σ, (ρ σ ^ 2)⁻¹) / (Module.finrank ℚ K : ℝ) ≤ 14 * (1 + H + Real.log (Nat.factorial F.P₀.g)) := by
    refine hMat.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hx1 : F.falt h - (F.P₀.g : ℝ) / 2 * Real.log Real.pi ≤ H := by
      have : 0 ≤ (F.P₀.g : ℝ) / 2 * Real.log Real.pi :=
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Real.pi_gt_three]))
      linarith [le_max_left (F.falt h) 0]
    refine max_le (by linarith) (max_le (by linarith) (by linarith))
  apply hC H _ hH0
  intro n' hn2 _
  obtain ⟨K'', _, _, _, _, _, h'', hbc'', hjet⟩ := hJ K F h ρ hh hρ K' x hx n' hn2
  obtain ⟨hfull'', hline⟩ := GlobalTheory.T.lattice_base_change_line_degree K K' K'' F.P₀.g h h' h'' F.lieLat x hfull hbc hbc''
  have hx'' : (fun i => algebraMap K' K'' (x i)) ≠ 0 := by
    intro e; apply hx; funext i
    have := congrFun e i
    simpa using this
  have hn' : 0 < 4 * n' := by omega
  have hslope := GlobalTheory.T.jet_slope_degree_inequality K'' F.P₀.g h'' (latBC K'' F.lieLat) _ n' _ _ hfull'' hx''
    (fun i σ _ => jetBd_pos _ _ _ _ hn' (hρpos _)) hjet
  rw [hline] at hslope
  set s := deg h' (lineLat (latBC K' F.lieLat) x)
  set T := 1 / 2 + Real.log (Nat.factorial F.P₀.g) / 2 + ((F.P₀.g : ℝ) / 2) * Real.log (4 * n') +
    F.P₀.g * cJ F.P₀.g + ((F.P₀.g : ℝ) / 2) * Real.log (2 + H)
  set large₂ := Real.log (Real.exp 1 * (4 * n') * n')
  have hterm : ∀ i ∈ Finset.range (n' + 1),
      meanLog K'' (fun σ => jetBd F.P₀.g (4 * n') i (ρ (σ.comp (algebraMap K K'')))) ≤ (i : ℝ) / 2 * large₂ + T := by
    intro i hi
    unfold meanLog
    rw [GlobalTheory.T.average_embeddings_field_extension K K'' (fun τ => Real.log (jetBd F.P₀.g (4 * n') i (ρ τ)))]
    exact GlobalTheory.T.jet_bound_log_average_le F.P₀.g K ρ H n' i hH0 hρpos hMat' (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
    ← Finset.sum_div, sum_range_cast_id] at hsum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib, sum_range_cast_id] at hslope

  have hν : ((n' : ℝ) + 1) * (-H / 2 - (F.P₀.g / 4) * Real.log (2 * Real.pi)) ≤
      ((n' : ℝ) + 1) * (-F.falt h / 2 + (F.P₀.g : ℝ) / 4 * Real.log ((4 * n' : ℕ) / (2 * Real.pi))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : 0 ≤ Real.log ((4 * n' : ℕ) : ℝ) := Real.log_natCast_nonneg _
    rw [Real.log_div (by positivity) (by positivity)]
    have : 0 ≤ (F.P₀.g : ℝ) / 4 * Real.log ((4 * n' : ℕ) : ℝ) := by positivity
    have : -F.falt h / 2 ≥ -H / 2 := by linarith [le_max_left (F.falt h) 0]
    nlinarith
  have hT : T = 1 / 2 + Real.log (Nat.factorial F.P₀.g) / 2 + ((F.P₀.g : ℝ) / 2) * Real.log (4 * n') +
    F.P₀.g * cJ F.P₀.g + ((F.P₀.g : ℝ) / 2) * Real.log (2 + H) := rfl
  have e1 : (n' : ℝ) * (n' + 1) / 2 / 2 * large₂ = (n' : ℝ) * (n' + 1) / 4 * large₂ := by ring
  rw [e1] at hsum
  push_cast at hsum
  have hfin : ((n' : ℝ) + 1) * (-H / 2 - (F.P₀.g / 4) * Real.log (2 * Real.pi)) ≤
      -((n' : ℝ) * (n' + 1) / 2) * s + (n' : ℝ) * (n' + 1) / 4 * large₂ + ((n' : ℝ) + 1) * T := by
    linarith
  exact hfin
end GlobalTheory.LieSlopeProof
