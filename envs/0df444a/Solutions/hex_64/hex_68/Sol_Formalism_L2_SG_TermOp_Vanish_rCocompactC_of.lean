-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.rCocompactC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:54:07.23414+00:00
-- url     : https://prove2.me/submissions/6f33f87b-1ba9-44d0-bf2a-4ed256c9edc1

import Mathlib
import Definitions.hex_ff.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPf
import Definitions.hex_cf.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfConj
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMain
import Theorems.hex_f0.hex_81.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_gr_mul_inv
import Theorems.hex_08.hex_8f.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_mv_rat
import Theorems.hex_3f.hex_d5.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_mv_mkPt
import Theorems.hex_bd.hex_77.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_rset_iff
import Theorems.hex_0b.hex_4b.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_rset_mul
import Theorems.hex_31.hex_3d.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_rset_inv
import Theorems.hex_bc.hex_eb.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_cay_mem_rset
import Theorems.hex_64.hex_0d.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_sset_compact
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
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
import Theorems.hex_e8.hex_c3.Thm_Formalism_L2_SG_Pf_UnipB_JBv_graded
import Theorems.hex_02.hex_61.Thm_Formalism_L2_SG_Pf_UnipB_JBv_herm
import Theorems.hex_b0.hex_56.Thm_Formalism_L2_SG_Pf_UnipB_JBv_mul
import Theorems.hex_13.hex_de.Thm_Formalism_L2_SG_Pf_UnipB_Mv_inv
import Theorems.hex_f9.hex_8e.Thm_Formalism_L2_SG_Pf_UnipB_Mv_mul
import Theorems.hex_32.hex_4a.Thm_Formalism_L2_SG_Pf_UnipB_Mv_unitary
import Theorems.hex_58.hex_3d.Thm_Formalism_L2_SG_Pf_UnipB_lvk_f
import Theorems.hex_f6.hex_67.Thm_Formalism_L2_SG_Pf_UnipB_lvk_inl
import Theorems.hex_0d.hex_8a.Thm_Formalism_L2_SG_Pf_UnipB_lvk_le
import Theorems.hex_33.hex_aa.Thm_Formalism_L2_SG_Pf_UnipB_lvk_w
import Theorems.hex_84.hex_9c.Thm_Formalism_L2_SG_Pf_UnipB_map_conjTranspose
import Theorems.hex_04.hex_1f.Thm_Formalism_L2_SG_Pf_UnipB_uMat_eq
import Theorems.hex_e5.hex_0a.Thm_Formalism_L2_SG_Pf_Unip_cay_map
import Theorems.hex_09.hex_53.Thm_Formalism_L2_SG_Pf_Unip_cay_unitary
import Theorems.hex_aa.hex_14.Thm_Formalism_L2_SG_Pf_Unip_conj_proj
import Theorems.hex_19.hex_6b.Thm_Formalism_L2_SG_Pf_Unip_cover_of_steps
import Theorems.hex_ad.hex_92.Thm_Formalism_L2_SG_Pf_Unip_eq_zero_of_inPat
import Theorems.hex_15.hex_dd.Thm_Formalism_L2_SG_Pf_Unip_inPat_map
import Theorems.hex_b5.hex_a9.Thm_Formalism_L2_SG_Pf_Unip_inPat_mono
import Theorems.hex_ee.hex_c9.Thm_Formalism_L2_SG_Pf_Unip_inPat_proj
import Theorems.hex_9c.hex_8e.Thm_Formalism_L2_SG_Pf_Unip_inPat_smul
import Theorems.hex_e4.hex_00.Thm_Formalism_L2_SG_Pf_Unip_inPat_sub
import Theorems.hex_40.hex_18.Thm_Formalism_L2_SG_Pf_Unip_mul_comm_one
import Theorems.hex_a2.hex_93.Thm_Formalism_L2_SG_Pf_Unip_pow_eq_zero_of_inPat
import Theorems.hex_9b.hex_80.Thm_Formalism_L2_SG_Pf_Unip_proj_skew
import Theorems.hex_4b.hex_f3.Thm_Formalism_L2_SG_Pf_Unip_step_mat
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_c5.hex_ad.Thm_P2M_Formalism_L2_SG_Pf_UnipB_Bv_mul_Bv__50989f58a12d
import Theorems.hex_47.hex_59.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JBv__graded_7d8451dad6d3
import Theorems.hex_77.hex_4b.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JBv__herm_227773abe7ae
import Theorems.hex_f6.hex_6b.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JBv__mul_2d583111494c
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_f
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_inl
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_w
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
open Formalism.L2.SG.Full
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution (h1 : RatApprox) (h2 : RatMem) : RCocompactC := by
  intro D X Y u u' t
  obtain ⟨M, hMU, hMx, -, hMc⟩ := t.rep.2.1
  have hx : ∀ v, uMat (t.pt.1 v) = (X.B.I.P v)⁻¹ * (M : Matrix _ _ _).map (X.B.I.φ v) * X.B.I.P v := hMx
  obtain ⟨d, hd, hmem⟩ := h2 D X Y u u' t M hMU hMc
  choose C hC using fun k : ℕ => h1 D X M hMU (k + 1) (by omega) d hd
  have hGG : ∀ v, (Gr X (M : Matrix _ _ _)).map (X.B.I.φ v) * (Gr X (↑M⁻¹ : Matrix _ _ _)).map (X.B.I.φ v) = 1 :=
    fun v => by rw [← Matrix.map_mul, rcm_gr_mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hGu : ∀ v, ((Gr X (M : Matrix _ _ _)).map (X.B.I.φ v))ᴴ * JBv X v * (Gr X (M : Matrix _ _ _)).map (X.B.I.φ v) =
      JBv X v := fun v => by rw [← rcm_mv_rat X hx v]; exact Mv_unitary X v _
  let R : ℕ → Set X.B.I.Ginf := fun k => {r | r ∈ Rset t ∧ ∀ v, InPat (lvk X) (k + 1) (Mv X v r - 1)}
  have hm : ∀ x ∈ R (2 * D.R.rS + 1), x = 1 := by
    intro x hxR
    funext v
    have h0 : Mv X v x - 1 = 0 :=
      eq_zero_of_inPat (L := 2 * D.R.rS + 1 + 1) (fun i => by have := lvk_le X i; omega) (hxR.2 v)
    have hu : uMat (x v) = 1 := by rw [uMat_eq X v x, sub_eq_zero.1 h0, Matrix.mul_one, Bv_mul_Bv']
    exact Subtype.ext (Units.ext (by simpa using hu))
  have hstep : ∀ k < 2 * D.R.rS + 1, ∀ x ∈ R k, ∃ γ ∈ ROinf t, ∃ y ∈ R (k + 1), ∃ s ∈ rcm_Sset X (C k),
      x = γ * y * s := by
    intro k _ x hxk
    obtain ⟨hxR, hxl⟩ := hxk
    have hx1 := (rcm_rset_iff t hx x).1 hxR
    let P : InfinitePlace X.B.I.F → Matrix (Kap X) (Kap X) ℂ :=
      fun v => Formalism.L2.SG.Pf.Unip.proj (JBv X v) (JBv' X v) (Mv X v x - 1)
    have hPk : ∀ v, InPat (lvk X) (k + 1) (P v) := fun v => inPat_proj (JBv_graded X v) (JBv'_graded X v) (hxl v)
    have hPs : ∀ v, (P v)ᴴ * JBv X v = -(JBv X v * P v) :=
      fun v => proj_skew (JBv_herm X v) (JBv'_herm X v) (JBv'_mul X v) (JBv_mul X v) _
    have hPc : ∀ v, InPat (lvk X) 1 ((Gr X (↑M⁻¹ : Matrix _ _ _)).map (X.B.I.φ v) * P v *
        (Gr X (M : Matrix _ _ _)).map (X.B.I.φ v)) := by
      intro v
      show InPat (lvk X) 1 (_ * Formalism.L2.SG.Pf.Unip.proj (JBv X v) (JBv' X v) (Mv X v x - 1) * _)
      rw [conj_proj (JBv_herm X v) (JBv'_herm X v) (JBv'_mul X v) (JBv_mul X v) (hGu v) (hGG v)]
      have e : (Gr X (↑M⁻¹ : Matrix _ _ _)).map (X.B.I.φ v) * (Mv X v x - 1) * (Gr X (M : Matrix _ _ _)).map (X.B.I.φ v) =
          (Gr X (↑M⁻¹ : Matrix _ _ _)).map (X.B.I.φ v) * Mv X v x * (Gr X (M : Matrix _ _ _)).map (X.B.I.φ v) - 1 := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_comm_one (hGG v)]
      rw [e]
      exact inPat_proj (JBv_graded X v) (JBv'_graded X v) (hx1 v).2
    obtain ⟨Yr, hYk, hYc, hYs, hYd, hYC⟩ := hC k P fun v => ⟨hPk v, hPc v, hPs v⟩
    obtain ⟨g, hg, hgM⟩ := hmem Yr (inPat_mono (by omega) hYk) hYc hYs hYd
    have hYvk : ∀ v, InPat (lvk X) (k + 1) (Yr.map (X.B.I.φ v)) := fun v => inPat_map _ hYk
    have hYvs : ∀ v, (Yr.map (X.B.I.φ v))ᴴ * JBv X v = -(JBv X v * Yr.map (X.B.I.φ v)) := by
      intro v
      rw [map_conjTranspose, show JBv X v = (JB X).map (X.B.I.φ v) from rfl, ← Matrix.map_mul, ← Matrix.map_mul, hYs,
        Matrix.map_neg _ (fun a => map_neg _ a)]
    have hYvc : ∀ v, InPat (lvk X) 1 ((Gr X (↑M⁻¹ : Matrix _ _ _)).map (X.B.I.φ v) * Yr.map (X.B.I.φ v) *
        (Gr X (M : Matrix _ _ _)).map (X.B.I.φ v)) := by
      intro v
      rw [← Matrix.map_mul, ← Matrix.map_mul]
      exact inPat_map _ hYc
    let Z : InfinitePlace X.B.I.F → Matrix (Kap X) (Kap X) ℂ := fun v => P v - Yr.map (X.B.I.φ v)
    have hZk : ∀ v, InPat (lvk X) (k + 1) (Z v) := fun v => inPat_sub (hPk v) (hYvk v)
    have hZs : ∀ v, (Z v)ᴴ * JBv X v = -(JBv X v * Z v) := by
      intro v
      show (P v - Yr.map (X.B.I.φ v))ᴴ * JBv X v = -(JBv X v * (P v - Yr.map (X.B.I.φ v)))
      rw [conjTranspose_sub, Matrix.sub_mul, hPs, hYvs, Matrix.mul_sub]
      abel
    have hZc : ∀ v, InPat (lvk X) 1 ((Gr X (↑M⁻¹ : Matrix _ _ _)).map (X.B.I.φ v) * Z v *
        (Gr X (M : Matrix _ _ _)).map (X.B.I.φ v)) := by
      intro v
      show InPat (lvk X) 1 (_ * (P v - Yr.map (X.B.I.φ v)) * _)
      rw [Matrix.mul_sub, Matrix.sub_mul]
      exact inPat_sub (hPc v) (hYvc v)
    have hnil : ∀ v, ((⅟2 : ℂ) • Z v) ^ (2 * D.R.rS + 2) = 0 := fun v =>
      pow_eq_zero_of_inPat (k := k + 1) (by omega) (fun i => by have := lvk_le X i; omega) (inPat_smul _ (hZk v))
    have hZu : ∀ v, (Formalism.L2.SG.Pf.Unip.cay (2 * D.R.rS + 2) (Z v))ᴴ * JBv X v *
        Formalism.L2.SG.Pf.Unip.cay (2 * D.R.rS + 2) (Z v) = JBv X v := fun v => cay_unitary (hZs v) (hnil v)
    let c := rcm_mkPt X (fun v => Formalism.L2.SG.Pf.Unip.cay (2 * D.R.rS + 2) (Z v)) hZu
    have hcM : ∀ v, Mv X v c = Formalism.L2.SG.Pf.Unip.cay (2 * D.R.rS + 2) (Z v) := rcm_mv_mkPt X _ hZu
    have hgM' : ∀ v, Mv X v g = Formalism.L2.SG.Pf.Unip.cay (2 * D.R.rS + 2) (Yr.map (X.B.I.φ v)) :=
      fun v => by rw [hgM v, cay_map]
    have hgR : g ∈ Rset t :=
      rcm_cay_mem_rset t hx (fun v => Yr.map (X.B.I.φ v)) (fun v => inPat_mono (by omega) (hYvk v)) hYvc _ g hgM'
    have hcR : c ∈ Rset t := rcm_cay_mem_rset t hx Z (fun v => inPat_mono (by omega) (hZk v)) hZc _ c hcM
    refine ⟨g, hg, g⁻¹ * x * c⁻¹, ⟨rcm_rset_mul t (rcm_rset_mul t (rcm_rset_inv t hgR) hxR) (rcm_rset_inv t hcR), fun v => ?_⟩, c,
      ?_, by group⟩
    · rw [Mv_mul, Mv_mul, Mv_inv, Mv_inv, hgM' v, hcM v]
      have := step_mat (JBv_graded X v) (JBv'_graded X v) (JBv_herm X v) (JBv'_herm X v) (JBv'_mul X v)
        (JBv_mul X v) (2 * D.R.rS + 1) (Mv_unitary X v x) (hxl v) (hYvk v) (hYvs v)
      exact inPat_mono (by omega) this
    · intro v _
      refine ⟨Z v, ?_, rfl⟩
      refine Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have := hYC v i j
      show ‖(P v - Yr.map (X.B.I.φ v)) i j‖ ≤ C k
      rw [Matrix.sub_apply] at this ⊢
      rwa [norm_sub_rev]
  obtain ⟨K, hK, hcov⟩ := cover_of_steps (ROinf t)
    (fun a ha b hb => (ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin).mul_mem ha hb)
    (ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin).one_mem R (2 * D.R.rS + 1) hm (fun k => rcm_Sset X (C k))
    (fun k => rcm_sset_compact X (C k)) hstep
  refine ⟨K, hK, fun r hr => ?_⟩
  obtain ⟨γ, hγ, c, hc, e⟩ := hcov r ⟨hr, fun v => ((rcm_rset_iff t hx r).1 hr v).1⟩
  refine ⟨γ⁻¹, (ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin).inv_mem hγ, ?_⟩
  rw [e, ← mul_assoc, inv_mul_cancel, one_mul]
  exact hc
end Formalism.L2.SG.TermOp.Vanish
