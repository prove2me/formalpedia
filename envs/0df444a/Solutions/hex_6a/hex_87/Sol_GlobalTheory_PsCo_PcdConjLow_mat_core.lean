-- Prove2me | solution 1 for GlobalTheory.PsCo.PcdConjLow.mat_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:38.818916+00:00
-- url     : https://prove2.me/submissions/883d182a-1ad4-4e03-96c3-6411b4c66396

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
import Theorems.hex_cf.hex_55.Thm_GlobalTheory_PsCo_PcdConjLow_jm_diag
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
noncomputable section
open Formalism.REAL (UJ KG toM)
open GlobalTheory.PsCo.Pc1 (rM Mode)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow
open Matrix
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PsCo.PcdConjLow
theorem _root_.solution (Y Yi : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) (hd : Function.Injective d)
    (hYYi : Y * Yi = 1) (hy : Yᴴ * Formalism.REAL.Jm ε * Y = Formalism.REAL.Jm ε)
    (hSK : diagonal d ∈ Formalism.REAL.Kset ε) (hK : Yi * diagonal d * Y ∈ Formalism.REAL.Kset ε) :
    Y ∈ Formalism.REAL.Kset ε := by
  have J2 : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := Formalism.REAL.Jm_mul_self ε
  have J2' : ∀ X : Matrix (Fin n) (Fin n) ℂ, Formalism.REAL.Jm ε * (Formalism.REAL.Jm ε * X) = X := by
    intro X; rw [← Matrix.mul_assoc, J2, Matrix.one_mul]
  have hYiY : Yi * Y = 1 := mul_eq_one_comm.mp hYYi
  have hYi : Yi = Formalism.REAL.Jm ε * Yᴴ * Formalism.REAL.Jm ε := by
    have h1 : Formalism.REAL.Jm ε * Yᴴ * Formalism.REAL.Jm ε * Y = 1 := by
      rw [show Formalism.REAL.Jm ε * Yᴴ * Formalism.REAL.Jm ε * Y = Formalism.REAL.Jm ε * (Yᴴ * Formalism.REAL.Jm ε * Y) by
        simp only [Matrix.mul_assoc], hy, J2]
    calc Yi = Formalism.REAL.Jm ε * Yᴴ * Formalism.REAL.Jm ε * Y * Yi := by rw [h1, Matrix.one_mul]
      _ = Formalism.REAL.Jm ε * Yᴴ * Formalism.REAL.Jm ε := by rw [Matrix.mul_assoc _ Y Yi, hYYi, Matrix.mul_one]
  set k := Yi * Matrix.diagonal d * Y with hk
  have hD : Y * k * Yi = Matrix.diagonal d := by
    rw [hk, show Y * (Yi * Matrix.diagonal d * Y) * Yi = (Y * Yi) * Matrix.diagonal d * (Y * Yi) by
      simp only [Matrix.mul_assoc], hYYi, Matrix.one_mul, Matrix.mul_one]

  have hMD : Y * Formalism.REAL.Jm ε * Yi * Matrix.diagonal d = Matrix.diagonal d * (Y * Formalism.REAL.Jm ε * Yi) := by
    rw [← hD]
    calc Y * Formalism.REAL.Jm ε * Yi * (Y * k * Yi) = Y * (Formalism.REAL.Jm ε * k) * Yi := by
          rw [show Y * Formalism.REAL.Jm ε * Yi * (Y * k * Yi) = Y * Formalism.REAL.Jm ε * (Yi * Y) * k * Yi by
            simp only [Matrix.mul_assoc], hYiY, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Y * (k * Formalism.REAL.Jm ε) * Yi := by rw [hK.2]
      _ = Y * k * Yi * (Y * Formalism.REAL.Jm ε * Yi) := by
          rw [show Y * k * Yi * (Y * Formalism.REAL.Jm ε * Yi) = Y * k * (Yi * Y) * Formalism.REAL.Jm ε * Yi by
            simp only [Matrix.mul_assoc], hYiY, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  obtain ⟨M, hMdef⟩ : ∃ M, Y * Formalism.REAL.Jm ε * Yi = M := ⟨_, rfl⟩
  have hMM : Y * Formalism.REAL.Jm ε * Yi * (Y * Formalism.REAL.Jm ε * Yi) = 1 := by
    rw [show Y * Formalism.REAL.Jm ε * Yi * (Y * Formalism.REAL.Jm ε * Yi) = Y * (Formalism.REAL.Jm ε * ((Yi * Y) * (Formalism.REAL.Jm ε * Yi))) by
      simp only [Matrix.mul_assoc], hYiY, Matrix.one_mul, J2', hYYi]
  have hP : Y * Yᴴ = Y * Formalism.REAL.Jm ε * Yi * Formalism.REAL.Jm ε := by
    rw [hYi]
    simp only [Matrix.mul_assoc, J2', J2, Matrix.mul_one]
  rw [hMdef] at hMD hMM hP
  have hMoff : ∀ i j, i ≠ j → M i j = 0 := by
    intro i j hij
    have h1 := congrFun (congrFun hMD i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    have h2 : (d i - d j) * M i j = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (hd.ne hij))

  have hMJ : M * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * M := by
    ext i j
    rw [jm_diag, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : i = j
    · rw [← hij]; ring
    · rw [hMoff i j hij]; ring
  have hPP : Y * Yᴴ * (Y * Yᴴ) = 1 := by
    calc Y * Yᴴ * (Y * Yᴴ) = M * Formalism.REAL.Jm ε * (M * Formalism.REAL.Jm ε) := by rw [hP]
      _ = M * (Formalism.REAL.Jm ε * M) * Formalism.REAL.Jm ε := by simp only [Matrix.mul_assoc]
      _ = M * (M * Formalism.REAL.Jm ε) * Formalism.REAL.Jm ε := by rw [← hMJ]
      _ = (M * M) * (Formalism.REAL.Jm ε * Formalism.REAL.Jm ε) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMM, J2, Matrix.one_mul]
  have hPoff : ∀ i j, i ≠ j → (Y * Yᴴ) i j = 0 := by
    intro i j hij
    rw [hP, jm_diag, Matrix.mul_diagonal, hMoff i j hij, zero_mul]
  have hPdiag : ∀ i, (Y * Yᴴ) i i = ((∑ j, ‖Y i j‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  have hP1 : Y * Yᴴ = 1 := by
    ext i j
    by_cases hij : i = j
    · rw [← hij]
      have h1 := congrFun (congrFun hPP i) i
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun b _ hb => by rw [hPoff i b (Ne.symm hb), zero_mul])
        (fun h => absurd (Finset.mem_univ i) h), hPdiag] at h1
      rw [hPdiag, Matrix.one_apply_eq]
      have h0 : (0 : ℝ) ≤ ∑ j, ‖Y i j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      have h2 : (∑ j, ‖Y i j‖ ^ 2) * (∑ j, ‖Y i j‖ ^ 2) = 1 := by
        rw [Matrix.one_apply_eq] at h1
        exact_mod_cast h1
      have h3 : ∑ j, ‖Y i j‖ ^ 2 = 1 := by nlinarith
      rw [h3]; simp
    · rw [hPoff i j hij, Matrix.one_apply_ne hij]
  have hYh : Yᴴ = Yi := by
    calc Yᴴ = Yi * Y * Yᴴ := by rw [hYiY, Matrix.one_mul]
      _ = Yi := by rw [Matrix.mul_assoc, hP1, Matrix.mul_one]
  have hY2 : Y = Formalism.REAL.Jm ε * (Y * Formalism.REAL.Jm ε) := by
    have h1 := congrArg Matrix.conjTranspose (hYh.trans hYi)
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Formalism.REAL.Jm_conjTranspose] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact hP1
  · conv_lhs => rw [hY2]
    simp only [Matrix.mul_assoc, J2, Matrix.mul_one]
end GlobalTheory.PsCo.PcdConjLow
