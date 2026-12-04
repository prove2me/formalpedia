-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.PtRepPf.dframe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:25:15.742083+00:00
-- url     : https://prove2.me/submissions/451e1013-948a-4c14-a426-904e8aaf5fec

import Mathlib
import Definitions.hex_8a.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfC
import Definitions.hex_42.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfD
import Theorems.hex_d6.hex_f1.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_norm_sq_star
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_74.hex_7d.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_T_ne
import Theorems.hex_94.hex_af.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_gf
import Theorems.hex_40.hex_f0.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_pair
import Theorems.hex_e7.hex_2f.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_w_fam
import Theorems.hex_5b.hex_2d.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_dl_top
import Theorems.hex_2f.hex_6f.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_eN_single
import Theorems.hex_68.hex_6b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_fam_cs
import Theorems.hex_cb.hex_33.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_fam_last
import Theorems.hex_59.hex_ff.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_hJ_UJ
import Theorems.hex_74.hex_d3.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_hJ_sum_left
import Theorems.hex_62.hex_1b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_hJ_sum_right
import Theorems.hex_f1.hex_a0.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_single_last_smul
import Theorems.hex_50.hex_9b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_swapJ
import Theorems.hex_db.hex_91.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_uMat_mul_inv
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ}
namespace Formalism.L2.SG.RealObj.InfCut.PtRepPf
theorem _root_.solution (A B : Fr ε r k) (he : B.e = A.e) (i0 : Fin k) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hZ : IsUnit Z.det)
    (hlt : A.T * B.T * ‖(Z⁻¹ *ᵥ Pi.single (Fin.last r) 1) (Fin.last r)‖ ^ 2 < 1)
    (g : Formalism.REAL.UJ ε) (y : Fin (r + 1) → Fin n → ℂ) (t : Fin (r + 1) → ℂ) (σ : ℝ) (hσ : 0 < σ)
    (htc : t ⬝ᵥ (Z⁻¹ *ᵥ Pi.single (Fin.last r) 1) = σ)
    (hgf : ∀ b, uMat g *ᵥ fam B.e B.z b = y b) (hgw : ∀ i, i ≠ i0 → uMat g *ᵥ B.wb i = A.wb i)
    (hp1 : ∀ a b, hJ ε (fam A.e A.z a) (y b) = Z a b)
    (hp4 : ∀ i b, hJ ε (A.wb i) (y b) = if i = i0 then t b else 0)
    (sc : ℝ) (hsc : 0 < sc) :
    ∃ φ : ℂ, star φ * φ = 1 ∧
      IsDFrame ε (famSc sc A.e A.z) (famSc sc A.e B.z) (uMat g) (uMat g⁻¹) A.wb B.wb i0 i0 1
        (Matrix.diagonal fun i => if i = i0 then φ else 1) := by
  classical
  unfold IsDFrame
  set L := Fin.last r with hL
  set c := Z⁻¹ *ᵥ Pi.single L 1 with hcdef
  have hZc : Z *ᵥ c = Pi.single L 1 := by rw [hcdef, mulVec_mulVec, mul_nonsing_inv _ hZ, one_mulVec]
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin (r + 1) → ℂ, lam = fun a => ((sc : ℂ) ^ (r - a.1))⁻¹ := ⟨_, rfl⟩
  have hscC : (sc : ℂ) ≠ 0 := by exact_mod_cast hsc.ne'
  have hl0 : ∀ a, lam a ≠ 0 := fun a => by rw [hlam]; exact inv_ne_zero (pow_ne_zero _ hscC)
  have hls : ∀ a, star (lam a) = lam a := fun a => by
    rw [hlam]; simp only [star_inv₀, star_pow, Complex.star_def, Complex.conj_ofReal]
  have hlL : lam L = 1 := by rw [hlam]; simp [hL]
  have hF : famSc sc A.e A.z = fun a => lam a • fam A.e A.z a := by rw [hlam]; rfl
  have hF' : famSc sc A.e B.z = fun a => lam a • fam B.e B.z a := by rw [hlam, he]; rfl
  have hgF' : ∀ b, uMat g *ᵥ famSc sc A.e B.z b = lam b • y b := fun b => by
    rw [hF', mulVec_smul, hgf]
  set Zs := Zhat ε (famSc sc A.e A.z) (famSc sc A.e B.z) (uMat g) with hZsdef
  have hZs : ∀ a b, Zs a b = lam a * lam b * Z a b := fun a b => by
    rw [hZsdef]
    show hJ ε (famSc sc A.e A.z a) (uMat g *ᵥ famSc sc A.e B.z b) = _
    rw [hgF', hF]
    simp only [hJ_smul_left, hJ_smul_right, hp1, hls]
    ring
  have hZsd : Zs = diagonal lam * Z * diagonal lam := by
    ext a b; rw [hZs, mul_diagonal, diagonal_mul]; ring
  have hDs : Zs.det ≠ 0 := by
    rw [hZsd, det_mul, det_mul, det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => hl0 a) (isUnit_iff_ne_zero.1 hZ))
      (Finset.prod_ne_zero_iff.2 fun a _ => hl0 a)
  have hDl : Dl Zs (r + 1) = Zs.det := dl_top Zs
  rw [hDl]
  have hmi : uMat g * uMat g⁻¹ = 1 := uMat_mul_inv g
  have hgi : ∀ q, uMat g *ᵥ (uMat g⁻¹ *ᵥ q) = q := fun q => by rw [mulVec_mulVec, hmi, one_mulVec]
  have hpv : ∀ p q, hJ ε p (uMat g⁻¹ *ᵥ q) = hJ ε (uMat g *ᵥ p) q := fun p q => by
    rw [← hJ_UJ ε g p (uMat g⁻¹ *ᵥ q), hgi]

  obtain ⟨ν, hνdef⟩ : ∃ ν : Fin (r + 1) → ℂ, ν = fun b => adjugate Zs b L * lam b := ⟨_, rfl⟩
  have hZν : Z *ᵥ ν = Pi.single L Zs.det := by
    funext a
    have h2 : lam a * (Z *ᵥ ν) a = Zs.det * (if a = L then 1 else 0) := by
      have h := congrFun (congrFun (mul_adjugate Zs) a) L
      rw [Matrix.mul_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at h
      rw [← h]
      simp only [mulVec, dotProduct, hνdef, Finset.mul_sum, hZs]
      exact Finset.sum_congr rfl fun b _ => by ring
    by_cases ha : a = L
    · rw [ha, hlL, one_mul, if_pos rfl, mul_one] at h2
      rw [ha, h2, Pi.single_eq_same]
    · rw [if_neg ha, mul_zero] at h2
      rw [Pi.single_eq_of_ne ha]
      exact (mul_eq_zero.1 h2).resolve_left (hl0 a)
  have hν : ν = Zs.det • c := by
    have : ν = Z⁻¹ *ᵥ (Z *ᵥ ν) := by rw [mulVec_mulVec, nonsing_inv_mul _ hZ, one_mulVec]
    rw [this, hZν, single_last_smul, mulVec_smul]
  obtain ⟨x', hx'v⟩ : ∃ x', xPr Zs (uMat g) (famSc sc A.e B.z) = x' := ⟨_, rfl⟩
  rw [hx'v]
  have hx'def : x' = ∑ b, ν b • y b := by
    rw [← hx'v]
    unfold xPr
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hgF', smul_smul, hνdef]
  have hPx' : ∀ i, hJ ε (A.wb i) x' = if i = i0 then Zs.det * σ else 0 := by
    intro i
    rw [hx'def, hJ_sum_right]
    simp only [hJ_smul_right, hp4]
    by_cases hi : i = i0
    · simp only [hi, if_true]
      have : ∑ b, ν b * t b = ν ⬝ᵥ t := rfl
      rw [this, hν, smul_dotProduct, dotProduct_comm, htc, smul_eq_mul]
    · simp [hi]
  have hnn : (Zs.det)⁻¹ • wCoord ε A.wb x' = Pi.single i0 (σ : ℂ) := by
    funext i
    simp only [Pi.smul_apply, wCoord, hPx', smul_eq_mul]
    by_cases hi : i = i0
    · rw [if_pos hi, hi, Pi.single_eq_same, ← mul_assoc, inv_mul_cancel₀ hDs, one_mul]
    · rw [if_neg hi, Pi.single_eq_of_ne hi, mul_zero]

  obtain ⟨ρ, hρdef⟩ : ∃ ρ : Fin (r + 1) → ℂ, ρ = fun a => adjugate Zs L a * lam a := ⟨_, rfl⟩
  obtain ⟨x, hxv⟩ : ∃ x, xUn Zs (famSc sc A.e A.z) = x := ⟨_, rfl⟩
  rw [hxv]
  have hxdef : x = ∑ a, star (ρ a) • fam A.e A.z a := by
    rw [← hxv]
    unfold xUn
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hF, hρdef]
    simp only [smul_smul, star_mul', hls, ← hL]
  have hρZ : ρ ᵥ* Z = Pi.single L Zs.det := by
    funext b
    have h2 : lam b * (ρ ᵥ* Z) b = Zs.det * (if L = b then 1 else 0) := by
      have h := congrFun (congrFun (adjugate_mul Zs) L) b
      rw [Matrix.mul_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at h
      rw [← h]
      simp only [vecMul, dotProduct, hρdef, Finset.mul_sum, hZs]
      exact Finset.sum_congr rfl fun a _ => by ring
    by_cases hb : b = L
    · rw [hb, hlL, one_mul, if_pos rfl, mul_one] at h2
      rw [hb, h2, Pi.single_eq_same]
    · rw [if_neg (Ne.symm hb), mul_zero] at h2
      rw [Pi.single_eq_of_ne hb]
      exact (mul_eq_zero.1 h2).resolve_left (hl0 b)
  have hρL : ρ L = Zs.det * c L := by
    have : ρ = Pi.single L Zs.det ᵥ* Z⁻¹ := by rw [← hρZ, vecMul_vecMul, mul_nonsing_inv _ hZ, vecMul_one]
    rw [this, single_vecMul, hcdef, mulVec_single_one]
    simp [Matrix.row, Matrix.col]
  have hxy : ∀ b, hJ ε x (y b) = if b = L then Zs.det else 0 := by
    intro b
    rw [hxdef, hJ_sum_left]
    simp only [hJ_smul_left, star_star, hp1]
    have := congrFun hρZ b
    simp only [vecMul, dotProduct] at this
    rw [this, Pi.single_apply]
  have hfx : ∀ a, hJ ε (fam A.e A.z a) x = if a = L then -(A.T : ℂ) * star (ρ L) else 0 := by
    intro a
    rw [hxdef, hJ_sum_right]
    simp only [hJ_smul_right, A.gf, ← hL]
    by_cases ha : a = L
    · simp [ha, Finset.sum_ite_eq']
      ring
    · simp [ha]
  have hxx : hJ ε x x = -(A.T : ℂ) * (ρ L * star (ρ L)) := by
    calc hJ ε x x = hJ ε (∑ a, star (ρ a) • fam A.e A.z a) x := by rw [← hxdef]
      _ = -(A.T : ℂ) * (ρ L * star (ρ L)) := by
        rw [hJ_sum_left]
        simp only [hJ_smul_left, star_star, hfx, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          if_true]
        ring

  have hwx : ∀ i, hJ ε (A.wb i) x = 0 := fun i => by
    rw [hxdef, hJ_sum_right]; simp [hJ_smul_right, A.w_fam]
  have hev : ∀ a, hJ ε (B.e a) (uMat g⁻¹ *ᵥ x) = 0 := fun a => by
    rw [hpv, ← fam_cs B.e B.z a, hgf, swapJ (hxy _), if_neg (Fin.castSucc_ne_last a), star_zero]
  have hzv : hJ ε B.z (uMat g⁻¹ *ᵥ x) = star Zs.det := by
    rw [hpv, ← fam_last B.e B.z, hgf, swapJ (hxy _), if_pos rfl]
  have hwv : ∀ i, i ≠ i0 → hJ ε (B.wb i) (uMat g⁻¹ *ᵥ x) = 0 := fun i hi => by
    rw [hpv, hgw i hi, hwx]
  obtain ⟨κ, hκdef⟩ : ∃ κ, hJ ε (B.wb i0) (uMat g⁻¹ *ᵥ x) = κ := ⟨_, rfl⟩
  have hsumv : ∑ i, hJ ε (B.wb i) (uMat g⁻¹ *ᵥ x) * star (hJ ε (B.wb i) (uMat g⁻¹ *ᵥ x)) = κ * star κ := by
    rw [Finset.sum_eq_single i0 (fun j _ hj => by rw [hwv j hj, star_zero, mul_zero]) (by simp), hκdef]
  have key := B.pair (uMat g⁻¹ *ᵥ x) (uMat g⁻¹ *ᵥ x) hev hev
  rw [hJ_UJ, hxx, hsumv, hzv, star_star, hρL] at key
  have hκ : κ ≠ 0 := by
    intro h0
    rw [h0, star_zero, mul_zero, add_zero, star_mul'] at key
    have hT'inv : (B.T : ℂ) * (B.T : ℂ)⁻¹ = 1 := mul_inv_cancel₀ B.T_ne
    have hC : star Zs.det * Zs.det * (1 - (A.T : ℂ) * B.T * (star (c L) * c L)) = 0 := by
      linear_combination (B.T : ℂ) * key - (star Zs.det * Zs.det) * hT'inv
    rw [norm_sq_star, norm_sq_star] at hC
    have hreal : ‖Zs.det‖ ^ 2 * (1 - A.T * B.T * ‖c L‖ ^ 2) = 0 := by exact_mod_cast hC
    have hpos : 0 < ‖Zs.det‖ ^ 2 * (1 - A.T * B.T * ‖c L‖ ^ 2) :=
      mul_pos (by positivity) (by linarith)
    linarith
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℂ, ζ = (star Zs.det)⁻¹ * κ := ⟨_, rfl⟩
  have hζ : ζ ≠ 0 := by rw [hζdef]; exact mul_ne_zero (inv_ne_zero (star_ne_zero.2 hDs)) hκ
  have hnn' : (star Zs.det)⁻¹ • wCoord ε B.wb (uMat g⁻¹ *ᵥ x) = Pi.single i0 ζ := by
    funext i
    simp only [Pi.smul_apply, wCoord, smul_eq_mul]
    by_cases hi : i = i0
    · rw [hi, hκdef, Pi.single_eq_same, hζdef]
    · rw [hwv i hi, Pi.single_eq_of_ne hi, mul_zero]
  have hnz : (‖ζ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hζ
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℂ, φ = ζ * (‖ζ‖ : ℂ)⁻¹ := ⟨_, rfl⟩
  have hφ : star φ * φ = 1 := by
    have h1 : star ζ * ζ = (‖ζ‖ : ℂ) ^ 2 := by rw [Complex.star_def, Complex.conj_mul']
    have h2 : star (‖ζ‖ : ℂ) = ‖ζ‖ := by rw [Complex.star_def, Complex.conj_ofReal]
    rw [hφdef, star_mul', star_inv₀, h2]
    field_simp
    linear_combination h1
  refine ⟨φ, hφ, one_mem _, ?_, ?_, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext i
    by_cases hi : i = i0
    · simp only [hi, if_true, Pi.star_apply]; rw [mul_comm]; exact hφ
    · simp [hi]
  · rw [hnn, eN_single, Complex.norm_of_nonneg hσ.le, one_mulVec]
    funext j
    by_cases hj : j = i0
    · subst hj; simp [hσ.ne']
    · simp [hj]
  · rw [hnn', eN_single, diagonal_mulVec_single]
    funext j
    by_cases hj : j = i0
    · subst hj; simp only [if_true, mul_one, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, hφdef]
      push_cast; ring
    · simp [hj]
  · intro y' hf hgF
    have hf1 : ∀ a, hJ ε (fam A.e A.z a) y' = 0 := fun a => by
      have := hf a
      simp only [hF, hJ_smul_left, hls] at this
      exact (mul_eq_zero.1 this).resolve_left (hl0 a)
    have hy1 : ∀ b, hJ ε (y b) y' = 0 := fun b => by
      have := hgF b
      rw [hgF', hJ_smul_left, hls] at this
      exact (mul_eq_zero.1 this).resolve_left (hl0 b)

    have hex' : ∀ a, hJ ε (A.e a) x' = 0 := fun a => by
      rw [← fam_cs A.e A.z a, hx'def, hJ_sum_right]
      simp only [hJ_smul_right, hp1]
      have := congrFun hZν (Fin.castSucc a)
      simp only [mulVec, dotProduct] at this
      rw [show ∑ b, ν b * Z (Fin.castSucc a) b = ∑ b, Z (Fin.castSucc a) b * ν b from
        Finset.sum_congr rfl fun b _ => mul_comm _ _, this, Pi.single_eq_of_ne (Fin.castSucc_ne_last a)]
    have hey' : ∀ a, hJ ε (A.e a) y' = 0 := fun a => by rw [← fam_cs A.e A.z a]; exact hf1 _
    have hzy : hJ ε A.z y' = 0 := by rw [← fam_last A.e A.z]; exact hf1 _
    have hx'y : hJ ε x' y' = 0 := by
      rw [hx'def, hJ_sum_left]; simp [hJ_smul_left, hy1]
    have hpr := A.pair x' y' hex' hey'
    have hsum : ∑ i, hJ ε (A.wb i) y' * star (hJ ε (A.wb i) x') =
        hJ ε (A.wb i0) y' * star (Zs.det * σ) := by
      rw [Finset.sum_eq_single i0 (fun j _ hj => by rw [hPx', if_neg hj, star_zero, mul_zero]) (by simp),
        hPx', if_pos rfl]
    rw [hsum, hx'y, hzy] at hpr
    simp only [mul_zero, zero_mul, zero_add] at hpr
    have hne : star (Zs.det * (σ : ℂ)) ≠ 0 :=
      star_ne_zero.2 (mul_ne_zero hDs (by exact_mod_cast hσ.ne'))
    have hPy0 := (mul_eq_zero.1 hpr.symm).resolve_right hne

    have hev' : ∀ a, hJ ε (B.e a) (uMat g⁻¹ *ᵥ y') = 0 := fun a => by
      rw [hpv, ← fam_cs B.e B.z a, hgf]; exact hy1 _
    have hzv' : hJ ε B.z (uMat g⁻¹ *ᵥ y') = 0 := by
      rw [hpv, ← fam_last B.e B.z, hgf]; exact hy1 _
    have hvv' : hJ ε (uMat g⁻¹ *ᵥ x) (uMat g⁻¹ *ᵥ y') = 0 := by
      rw [hJ_UJ, hxdef, hJ_sum_left]; simp [hJ_smul_left, hf1]
    have hpr2 := B.pair (uMat g⁻¹ *ᵥ x) (uMat g⁻¹ *ᵥ y') hev hev'
    have hsum2 : ∑ i, hJ ε (B.wb i) (uMat g⁻¹ *ᵥ y') * star (hJ ε (B.wb i) (uMat g⁻¹ *ᵥ x)) =
        hJ ε (B.wb i0) (uMat g⁻¹ *ᵥ y') * star κ := by
      rw [Finset.sum_eq_single i0 (fun j _ hj => by rw [hwv j hj, star_zero, mul_zero]) (by simp), hκdef]
    rw [hsum2, hvv', hzv'] at hpr2
    simp only [mul_zero, zero_mul, zero_add] at hpr2
    have hPv0 := (mul_eq_zero.1 hpr2.symm).resolve_right (star_ne_zero.2 hκ)
    rw [one_mulVec, star_eq_conjTranspose, diagonal_conjTranspose]
    funext i
    rw [mulVec_diagonal]
    simp only [wCoord]
    by_cases hi : i = i0
    · rw [hi, hPv0, hPy0, mul_zero]
    · rw [hpv, hgw i hi]; simp [hi]
end Formalism.L2.SG.RealObj.InfCut.PtRepPf
