-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.DFrameAtPf.dframe_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:34:42.857468+00:00
-- url     : https://prove2.me/submissions/b6cea3fa-aaca-42be-9dd1-ba37d1f4bb2a

import Mathlib
import Definitions.hex_15.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPfA
import Definitions.hex_38.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPfB
import Theorems.hex_7e.hex_9c.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_lamS_last
import Theorems.hex_8a.hex_25.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_lamS_star
import Theorems.hex_dd.hex_b9.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_lamS_ne
import Theorems.hex_38.hex_cd.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_famSc_eq
import Theorems.hex_ba.hex_e2.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_dot_swap
import Theorems.hex_98.hex_2c.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_unit_dot
import Theorems.hex_bd.hex_0e.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_pairW
import Theorems.hex_f2.hex_4e.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_sum_gram
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b1.hex_15.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_exists_unitary_of_gram
import Theorems.hex_94.hex_af.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_gf
import Theorems.hex_90.hex_13.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_dl_r
import Theorems.hex_5b.hex_2d.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_dl_top
import Theorems.hex_68.hex_6b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_fam_cs
import Theorems.hex_cb.hex_33.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_fam_last
import Theorems.hex_a2.hex_80.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_gv_facts
import Theorems.hex_59.hex_ff.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_hJ_UJ
import Theorems.hex_74.hex_d3.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_hJ_sum_left
import Theorems.hex_62.hex_1b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_hJ_sum_right
import Theorems.hex_0d.hex_cb.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_hJ_zero_right
import Theorems.hex_d6.hex_f1.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_norm_sq_star
import Theorems.hex_db.hex_91.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_uMat_mul_inv
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Matrix Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.DFrameAtPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.PtRepPf
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ}
namespace Formalism.L2.SG.Pf.Carrier.DFrameAtPf
theorem _root_.solution (A B : Fr ε r k) (he : B.e = A.e) (i0 : Fin k) (g : Formalism.REAL.UJ ε) (sc : ℝ) (hsc : sc ≠ 0)
    (hG : 0 < Gv A.T B.T (Zhat ε (famSc sc A.e A.z) (famSc sc A.e B.z) (uMat g))) :
    ∃ h h' : Matrix (Fin k) (Fin k) ℂ,
      IsDFrame ε (famSc sc A.e A.z) (famSc sc A.e B.z) (uMat g) (uMat g⁻¹) A.wb B.wb i0 i0 h h' := by
  classical
  obtain ⟨hZu, -⟩ := gv_facts A.T_pos B.T_pos _ hG
  set f := famSc sc A.e A.z with hfdef
  set f' := famSc sc A.e B.z with hf'def
  set Gm := uMat g with hGm
  set Gi := uMat g⁻¹ with hGi
  set Zs := Zhat ε f f' Gm with hZs
  have hD : Zs.det ≠ 0 := isUnit_iff_ne_zero.1 hZu
  have hDl : Formalism.L2.SG.RealObj.Dl Zs (r + 1) = Zs.det := dl_top Zs
  have hDr : Formalism.L2.SG.RealObj.Dl Zs r = adjugate Zs (Fin.last r) (Fin.last r) := dl_r Zs

  have hfa : ∀ a : Fin r, f (Fin.castSucc a) = lamS r sc (Fin.castSucc a) • A.e a := fun a => by
    rw [hfdef, famSc_eq]
    show lamS r sc (Fin.castSucc a) • fam A.e A.z (Fin.castSucc a) = _
    rw [fam_cs]
  have hfL : f (Fin.last r) = A.z := by rw [hfdef, famSc_eq]; simp only [lamS_last, fam_last, one_smul]
  have hfB : f' = fun a => lamS r sc a • fam B.e B.z a := by rw [hf'def, famSc_eq, he]
  have hf'a : ∀ a : Fin r, f' (Fin.castSucc a) = lamS r sc (Fin.castSucc a) • B.e a := fun a => by
    rw [hfB]
    show lamS r sc (Fin.castSucc a) • fam B.e B.z (Fin.castSucc a) = _
    rw [fam_cs]
  have hf'L : f' (Fin.last r) = B.z := by rw [hfB]; simp only [lamS_last, fam_last, one_smul]
  have hgf : ∀ b c, hJ ε (f b) (f c) = if b = Fin.last r ∧ c = Fin.last r then -(A.T : ℂ) else 0 := by
    intro b c
    rw [hfdef, famSc_eq]
    simp only
    rw [hJ_smul_left, hJ_smul_right, lamS_star, A.gf]
    split_ifs with h
    · rw [h.1, h.2, lamS_last]; ring
    · ring
  have hgf' : ∀ b c, hJ ε (Gm *ᵥ f' b) (Gm *ᵥ f' c) =
      if b = Fin.last r ∧ c = Fin.last r then -(B.T : ℂ) else 0 := by
    intro b c
    rw [hGm, hJ_UJ, hfB]
    simp only
    rw [hJ_smul_left, hJ_smul_right, lamS_star, B.gf]
    split_ifs with h
    · rw [h.1, h.2, lamS_last]; ring
    · ring
  have hGG : ∀ q, Gm *ᵥ (Gi *ᵥ q) = q := fun q => by rw [mulVec_mulVec, hGm, hGi, uMat_mul_inv, one_mulVec]
  have hpv : ∀ p q, hJ ε p (Gi *ᵥ q) = hJ ε (Gm *ᵥ p) q := fun p q => by
    rw [← hJ_UJ ε g p (Gi *ᵥ q), ← hGm, hGG]
  have hGi2 : ∀ p q, hJ ε (Gi *ᵥ p) (Gi *ᵥ q) = hJ ε p q := fun p q => hJ_UJ ε g⁻¹ p q
  have heA : ∀ y, hJ ε (f (Fin.last r)) y = 0 ∨ True → (∀ a, hJ ε (f a) y = if a = Fin.last r then hJ ε A.z y else 0) →
      ∀ a, hJ ε (A.e a) y = 0 := fun y _ hy a => by
    have h := hy (Fin.castSucc a)
    rw [hfa, hJ_smul_left, lamS_star, if_neg (Fin.castSucc_ne_last a)] at h
    exact (mul_eq_zero.1 h).resolve_left (lamS_ne hsc _)
  have heB : ∀ y, (∀ b, hJ ε (f' b) y = if b = Fin.last r then hJ ε B.z y else 0) → ∀ a, hJ ε (B.e a) y = 0 :=
    fun y hy a => by
      have h := hy (Fin.castSucc a)
      rw [hf'a, hJ_smul_left, lamS_star, if_neg (Fin.castSucc_ne_last a)] at h
      exact (mul_eq_zero.1 h).resolve_left (lamS_ne hsc _)

  set x' := xPr Zs Gm f' with hx'
  have hfx' : ∀ a, hJ ε (f a) x' = if a = Fin.last r then Zs.det else 0 := by
    intro a
    rw [hx', xPr, hJ_sum_right]
    simp only [hJ_smul_right]
    have h := congrFun (congrFun (mul_adjugate Zs) a) (Fin.last r)
    rw [Matrix.mul_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at h
    have h2 : ∑ b, adjugate Zs b (Fin.last r) * hJ ε (f a) (Gm *ᵥ f' b) =
        ∑ b, Zs a b * adjugate Zs b (Fin.last r) := Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [h2, h]
    split_ifs <;> simp
  have hzx' : hJ ε A.z x' = Zs.det := by have h := hfx' (Fin.last r); rwa [hfL, if_pos rfl] at h
  have hex' : ∀ a, hJ ε (A.e a) x' = 0 := heA x' (Or.inr trivial) fun a => by
    rw [hfx', hzx']
  have hx'x' : hJ ε x' x' = star (adjugate Zs (Fin.last r) (Fin.last r)) *
      adjugate Zs (Fin.last r) (Fin.last r) * (-(B.T : ℂ)) := by
    rw [hx']; unfold xPr
    exact sum_gram (fun b => Gm *ᵥ f' b) _ hgf' _ _

  set x := xUn Zs f with hx
  have hxf : ∀ b, hJ ε x (Gm *ᵥ f' b) = if b = Fin.last r then Zs.det else 0 := by
    intro b
    rw [hx, xUn, hJ_sum_left]
    simp only [hJ_smul_left, star_star]
    have h := congrFun (congrFun (adjugate_mul Zs) (Fin.last r)) b
    rw [Matrix.mul_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at h
    rw [show ∑ a, adjugate Zs (Fin.last r) a * hJ ε (f a) (Gm *ᵥ f' b) =
      ∑ a, adjugate Zs (Fin.last r) a * Zs a b from rfl, h]
    by_cases hb : b = Fin.last r
    · subst hb; simp
    · rw [if_neg hb, if_neg (Ne.symm hb), mul_zero]
  have hf'x : ∀ b, hJ ε (f' b) (Gi *ᵥ x) = if b = Fin.last r then star Zs.det else 0 := by
    intro b
    rw [hpv, ← hJ_conj, hxf]
    split_ifs <;> simp
  have hzx : hJ ε B.z (Gi *ᵥ x) = star Zs.det := by have h := hf'x (Fin.last r); rwa [hf'L, if_pos rfl] at h
  have hex : ∀ a, hJ ε (B.e a) (Gi *ᵥ x) = 0 := heB _ fun b => by rw [hf'x, hzx]
  have hxx : hJ ε (Gi *ᵥ x) (Gi *ᵥ x) = star (star (adjugate Zs (Fin.last r) (Fin.last r))) *
      star (adjugate Zs (Fin.last r) (Fin.last r)) * (-(A.T : ℂ)) := by
    rw [hGi2, hx]; unfold xUn
    exact sum_gram f _ hgf _ _

  have hGv : Gv A.T B.T Zs = ‖Zs.det‖ ^ 2 - A.T * B.T * ‖adjugate Zs (Fin.last r) (Fin.last r)‖ ^ 2 := by
    unfold Gv; rw [hDl, hDr]
  have hTA : (A.T : ℂ) ≠ 0 := by exact_mod_cast A.T_pos.ne'
  have hTB : (B.T : ℂ) ≠ 0 := by exact_mod_cast B.T_pos.ne'
  have hw1 : wCoord ε A.wb x' ≠ 0 := by
    intro h0
    have h := pairW A x' x' hex' hex'
    rw [h0, dotProduct_zero, add_zero, hzx', hx'x'] at h
    have hn1 : star Zs.det * Zs.det = (‖Zs.det‖ : ℂ) ^ 2 := by rw [norm_sq_star]; push_cast; ring
    have hn2 : star (adjugate Zs (Fin.last r) (Fin.last r)) * adjugate Zs (Fin.last r) (Fin.last r) =
        (‖adjugate Zs (Fin.last r) (Fin.last r)‖ : ℂ) ^ 2 := by rw [norm_sq_star]; push_cast; ring
    have hTi : (A.T : ℂ) * (A.T : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hTA
    have h3 : ((Gv A.T B.T Zs : ℝ) : ℂ) = 0 := by
      rw [hGv]; push_cast
      linear_combination (-1 : ℂ) * hn1 + ((A.T : ℂ) * B.T) * hn2 + (A.T : ℂ) * h +
        (-(Zs.det * star Zs.det)) * hTi
    have : Gv A.T B.T Zs = 0 := by exact_mod_cast h3
    linarith
  have hw2 : wCoord ε B.wb (Gi *ᵥ x) ≠ 0 := by
    intro h0
    have h := pairW B _ _ hex hex
    rw [h0, dotProduct_zero, add_zero, hzx, hxx] at h
    simp only [star_star] at h
    have hn1 : star Zs.det * Zs.det = (‖Zs.det‖ : ℂ) ^ 2 := by rw [norm_sq_star]; push_cast; ring
    have hn2 : adjugate Zs (Fin.last r) (Fin.last r) * star (adjugate Zs (Fin.last r) (Fin.last r)) =
        (‖adjugate Zs (Fin.last r) (Fin.last r)‖ : ℂ) ^ 2 := by rw [mul_comm, norm_sq_star]; push_cast; ring
    have hTi : (B.T : ℂ) * (B.T : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hTB
    have h3 : ((Gv A.T B.T Zs : ℝ) : ℂ) = 0 := by
      rw [hGv]; push_cast
      linear_combination (-1 : ℂ) * hn1 + ((A.T : ℂ) * B.T) * hn2 + (B.T : ℂ) * h +
        (-(star Zs.det * Zs.det)) * hTi
    have : Gv A.T B.T Zs = 0 := by exact_mod_cast h3
    linarith
  set nn := (Formalism.L2.SG.RealObj.Dl Zs (r + 1))⁻¹ • wCoord ε A.wb x' with hnn
  set nn' := (star (Formalism.L2.SG.RealObj.Dl Zs (r + 1)))⁻¹ • wCoord ε B.wb (Gi *ᵥ x) with hnn'
  have hnn0 : nn ≠ 0 := smul_ne_zero (inv_ne_zero (by rw [hDl]; exact hD)) hw1
  have hnn0' : nn' ≠ 0 := smul_ne_zero (inv_ne_zero (by rw [hDl, star_ne_zero]; exact hD)) hw2
  set u := ((eN nn : ℂ))⁻¹ • nn with hu
  set u' := ((eN nn' : ℂ))⁻¹ • nn' with hu'
  have huu : star u ⬝ᵥ u = 1 := unit_dot nn hnn0
  have huu' : star u' ⬝ᵥ u' = 1 := unit_dot nn' hnn0'

  let cf : (Fin n → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ) × (Fin (r + 1) → ℂ) :=
    LinearMap.prod (LinearMap.pi fun a => formB ε (f a)) (LinearMap.pi fun b => formB ε (Gm *ᵥ f' b))
  let U0 := LinearMap.ker cf
  have hU0 : ∀ y ∈ U0, (∀ a, hJ ε (f a) y = 0) ∧ ∀ b, hJ ε (Gm *ᵥ f' b) y = 0 := fun y hy => by
    rw [LinearMap.mem_ker] at hy
    exact ⟨fun a => congrFun (congrArg Prod.fst hy) a, fun b => congrFun (congrArg Prod.snd hy) b⟩
  have hU0' : ∀ y, (∀ a, hJ ε (f a) y = 0) → (∀ b, hJ ε (Gm *ᵥ f' b) y = 0) → y ∈ U0 := fun y ha hb =>
    LinearMap.mem_ker.2 (Prod.ext (funext ha) (funext hb))
  have hAy : ∀ y ∈ U0, (∀ a, hJ ε (A.e a) y = 0) ∧ hJ ε A.z y = 0 := fun y hy => by
    obtain ⟨ha, -⟩ := hU0 y hy
    refine ⟨heA y (Or.inr trivial) fun a => ?_, by rw [← hfL]; exact ha _⟩
    rw [ha a]; split_ifs with h
    · rw [← hfL, ← h]; exact (ha a).symm
    · rfl
  have hBy : ∀ y ∈ U0, (∀ a, hJ ε (B.e a) (Gi *ᵥ y) = 0) ∧ hJ ε B.z (Gi *ᵥ y) = 0 := fun y hy => by
    obtain ⟨-, hb⟩ := hU0 y hy
    have h0 : ∀ b, hJ ε (f' b) (Gi *ᵥ y) = 0 := fun b => by rw [hpv]; exact hb b
    refine ⟨heB _ fun b => ?_, by rw [← hf'L]; exact h0 _⟩
    rw [h0 b]; split_ifs with h
    · rw [← hf'L, ← h]; exact (h0 b).symm
    · rfl
  have hG1 : ∀ y1 ∈ U0, ∀ y2 ∈ U0, star (wCoord ε B.wb (Gi *ᵥ y1)) ⬝ᵥ wCoord ε B.wb (Gi *ᵥ y2) =
      star (wCoord ε A.wb y1) ⬝ᵥ wCoord ε A.wb y2 := fun y1 h1 y2 h2 => by
    have hA := pairW A y1 y2 (hAy y1 h1).1 (hAy y2 h2).1
    have hB := pairW B _ _ (hBy y1 h1).1 (hBy y2 h2).1
    rw [(hAy y2 h2).2, mul_zero, zero_mul, zero_add] at hA
    rw [(hBy y2 h2).2, mul_zero, zero_mul, zero_add, hGi2] at hB
    rw [← hA, ← hB]
  have hG2 : ∀ y ∈ U0, star (wCoord ε A.wb y) ⬝ᵥ u = 0 := fun y hy => by
    have hxy : hJ ε x' y = 0 := by
      rw [hx', xPr, hJ_sum_left]
      exact Finset.sum_eq_zero fun b _ => by rw [hJ_smul_left, (hU0 y hy).2 b, mul_zero]
    have h := pairW A y x' (hAy y hy).1 hex'
    rw [(hAy y hy).2, star_zero, mul_zero, zero_add, ← hJ_conj, hxy, star_zero] at h
    rw [hu, hnn, dotProduct_smul, dotProduct_smul, ← h, smul_zero, smul_zero]
  have hG3 : ∀ y ∈ U0, star (wCoord ε B.wb (Gi *ᵥ y)) ⬝ᵥ u' = 0 := fun y hy => by
    have hxy : hJ ε x y = 0 := by
      rw [hx, xUn, hJ_sum_left]
      exact Finset.sum_eq_zero fun a _ => by rw [hJ_smul_left, (hU0 y hy).1 a, mul_zero]
    have h := pairW B (Gi *ᵥ y) (Gi *ᵥ x) (hBy y hy).1 hex
    rw [(hBy y hy).2, star_zero, mul_zero, zero_add, hGi2, ← hJ_conj, hxy, star_zero] at h
    rw [hu', hnn', dotProduct_smul, dotProduct_smul, ← h, smul_zero, smul_zero]
  have key : ∀ (a b t : Fin k → ℂ) (c1 c2 : ℂ), star a ⬝ᵥ t = 0 → star t ⬝ᵥ b = 0 → star t ⬝ᵥ t = 1 →
      star (a + c1 • t) ⬝ᵥ (b + c2 • t) = star a ⬝ᵥ b + star c1 * c2 := by
    intro a b t c1 c2 h1 h2 h3
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, h2, h3,
      smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
    ring

  let wcL : (Fin k → Fin n → ℂ) → (Fin n → ℂ) →ₗ[ℂ] (Fin k → ℂ) := fun wb => LinearMap.pi fun i => formB ε (wb i)
  let α : U0 × ℂ →ₗ[ℂ] (Fin k → ℂ) :=
    LinearMap.coprod (wcL B.wb ∘ₗ Matrix.mulVecLin Gi ∘ₗ U0.subtype) (LinearMap.toSpanSingleton ℂ _ u')
  let β : U0 × ℂ →ₗ[ℂ] (Fin k → ℂ) :=
    LinearMap.coprod (wcL A.wb ∘ₗ U0.subtype) (LinearMap.toSpanSingleton ℂ _ u)
  have hα : ∀ (y : U0) (c : ℂ), α (y, c) = wCoord ε B.wb (Gi *ᵥ (y : Fin n → ℂ)) + c • u' := fun _ _ => rfl
  have hβ : ∀ (y : U0) (c : ℂ), β (y, c) = wCoord ε A.wb (y : Fin n → ℂ) + c • u := fun _ _ => rfl
  obtain ⟨ψ, hψU, hψ⟩ := exists_unitary_of_gram α β (by
    rintro ⟨y1, c1⟩ ⟨y2, c2⟩
    rw [hα, hα, hβ, hβ,
      key _ _ _ _ _ (hG3 y1 y1.2) (by rw [dot_swap, hG3 y2 y2.2, star_zero]) huu',
      key _ _ _ _ _ (hG2 y1 y1.2) (by rw [dot_swap, hG2 y2 y2.2, star_zero]) huu,
      hG1 y1 y1.2 y2 y2.2])
  have hψu : ψ *ᵥ u' = u := by
    have h := hψ (0, 1)
    have hwc0 : ∀ wb : Fin k → Fin n → ℂ, wCoord ε wb 0 = 0 := fun wb => funext fun i => hJ_zero_right ε _
    rw [hα, hβ] at h
    simpa [hwc0] using h
  have hψy : ∀ y ∈ U0, ψ *ᵥ wCoord ε B.wb (Gi *ᵥ y) = wCoord ε A.wb y := fun y hy => by
    have h := hψ (⟨y, hy⟩, 0)
    rw [hα, hβ, zero_smul, zero_smul, add_zero, add_zero] at h
    exact h

  obtain ⟨h, hhU, hh⟩ := exists_unitary_of_gram (LinearMap.toSpanSingleton ℂ _ (Pi.single i0 (1 : ℂ)))
    (LinearMap.toSpanSingleton ℂ _ u) (by
      intro c1 c2
      simp only [LinearMap.toSpanSingleton_apply, star_smul, smul_dotProduct, dotProduct_smul, huu]
      rw [dotProduct_single, Pi.star_apply, Pi.single_eq_same, star_one, mul_one])
  have hh1 : h *ᵥ Pi.single i0 1 = u := by simpa using hh 1
  have hψψ : star ψ * ψ = 1 := (Matrix.mem_unitaryGroup_iff').1 hψU
  have hhh : h * star h = 1 := (Matrix.mem_unitaryGroup_iff).1 hhU
  unfold IsDFrame
  refine ⟨h, star ψ * h, hhU, Submonoid.mul_mem _ (Unitary.star_mem hψU) hhU, hh1, ?_, ?_⟩
  · rw [← mulVec_mulVec, hh1, ← hψu, mulVec_mulVec, hψψ, one_mulVec]
  · intro y ha hb
    rw [star_mul, star_star, mulVec_mulVec, ← mul_assoc, hhh, one_mul]
    exact hψy y (hU0' y ha hb)
end Formalism.L2.SG.Pf.Carrier.DFrameAtPf
