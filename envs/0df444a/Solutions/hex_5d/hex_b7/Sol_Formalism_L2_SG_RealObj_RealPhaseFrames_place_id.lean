-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.RealPhaseFrames.place_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:13.407913+00:00
-- url     : https://prove2.me/submissions/cfaa8c4e-3fc9-4629-9539-157ceaad3e35

import Mathlib
import Definitions.hex_4b.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PointMatrixPhases
import Definitions.hex_09.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormRegularity
import Definitions.hex_75.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealPhaseFrames
import Theorems.hex_1a.hex_74.Thm_Formalism_L2_SG_RealObj_RealPhaseFrames_frameMat_spec
import Theorems.hex_8f.hex_06.Thm_Formalism_L2_SG_RealObj_RealPhaseFrames_sgLoF_eq
import Theorems.hex_c9.hex_e7.Thm_Formalism_L2_SG_RealObj_RealPhaseFrames_sgUpF_eq
import Theorems.hex_f3.hex_69.Thm_Formalism_L2_SG_RealObj_RealPhaseFrames_sgLoF_one
import Theorems.hex_3d.hex_95.Thm_Formalism_L2_SG_RealObj_RealPhaseFrames_sgUpF_one
import Theorems.hex_28.hex_e3.Thm_Formalism_L2_SG_RealObj_RealPhaseFrames_isLoUni_one
import Theorems.hex_c6.hex_a8.Thm_Formalism_L2_SG_RealObj_RealPhaseFrames_isUpUni_one
import Theorems.hex_ed.hex_9e.Thm_Formalism_L2_SG_RealObj_RealPhaseFrames_isUpUni_sgnT
import Theorems.hex_a0.hex_b4.Thm_Formalism_L2_SG_RealObj_RealPhaseFrames_sgLoF_map
import Theorems.hex_32.hex_0a.Thm_Formalism_L2_SG_RealObj_RealPhaseFrames_sgUpF_map
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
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
import Theorems.hex_dd.hex_4f.Thm_Formalism_L2_SG_Pf_PointMatrixPhases_decompSimpleF
import Theorems.hex_f6.hex_ce.Thm_Formalism_L2_SG_Pf_PointMatrixPhases_ptMat_mapPt
import Theorems.hex_35.hex_75.Thm_Formalism_L2_SG_Pf_PointMatrixPhases_sgLoF_mul
import Theorems.hex_bc.hex_48.Thm_Formalism_L2_SG_Pf_PointMatrixPhases_sgUpF_mul
import Theorems.hex_ea.hex_58.Thm_Formalism_L2_SG_RealObj_FormRegularity_isLoUni_map
import Theorems.hex_8b.hex_c4.Thm_Formalism_L2_SG_RealObj_FormRegularity_isLoUni_star
import Theorems.hex_22.hex_c7.Thm_Formalism_L2_SG_RealObj_FormRegularity_isUpUni_map
import Theorems.hex_a2.hex_61.Thm_Formalism_L2_SG_RealObj_FormRegularity_sgn_adj
import Theorems.hex_c6.hex_1d.Thm_Formalism_L2_SG_RealObj_FormRegularity_sgn_sq
import Theorems.hex_4c.hex_67.Thm_Formalism_L2_SG_RealObj_FormRegularity_zhatO_eq
import Theorems.hex_ff.hex_b0.Thm_Formalism_L2_SG_RealObj_FormRegularity_zx_eq
import Theorems.hex_2c.hex_67.Thm_Formalism_L2_SG_RealObj_HermitianBlockSpans_hJ_map
import Theorems.hex_53.hex_32.Thm_Formalism_L2_SG_RealObj_HermitianSumRootCoordinateFrames_FrameAtV_holds
import Theorems.hex_d4.hex_cf.Thm_Formalism_L2_SG_RealObj_HermitianSumRootCoordinateFrames_RootCoordFrame_holds
import Theorems.hex_5d.hex_62.Thm_Formalism_L2_SG_RealObj_HermitianSumRootCoordinateFrames_ZhatNAct_holds
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_32.hex_a1.Thm_Formalism_MainNotions_BridgeLemma_bru_lo_mul
import Theorems.hex_f3.hex_83.Thm_Formalism_MainNotions_BridgeLemma_bru_up_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_94.hex_5d.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_uMat_inv_mul__dfadc70623e4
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.RealPhaseFrames
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.HermitianBlockSpans Formalism.L2.SG.RealObj.RootCoordinateFrames Formalism.L2.SG.Pf.PointMatrixPhases
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.RealObj.RealPhaseFrames
theorem _root_.solution (u u' : D.what₂.Word) {γ γw g g' : X.B.I.Ginf} (hg : g ∈ X.SinfU u) (hg' : g' ∈ X.SinfU u')
    (hdec : γ = g * γw * g'⁻¹) (w : Point D.host.E (D.R.rS + 1)) (hPt : IsPtRep X u u' w γw)
    (L U : Formalism.L2.SG.PairVal.MatR D) (hL : IsLoUni L) (hU : IsUpUni U)
    (hZ : ∀ v, ZhatO (ZX X u u' 1 γ v) = (L * ptMat w * U).map (fun x => X.B.I.φ v (X.ιE.symm x)))
    (v : InfinitePlace X.B.I.F) :
    ∑ a, star (rootCoord (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (fun a => rv X.B.I v (X.fR a))
        (rv X.B.I v (X.zR u)) (uMat (g v)) a) -
      ∑ a, rootCoord (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (fun a => rv X.B.I v (X.fR a))
        (rv X.B.I v (X.zR u')) (uMat (g' v)) a =
      -(X.B.I.φ v (X.ιE.symm (Formalism.L2.SG.PairVal.sgLo L + Formalism.L2.SG.PairVal.sgUp U))) := by
  set ε := X.B.I.ε v
  set e : Fin D.R.rS → Fin X.B.I.n → ℂ := fun a => rv X.B.I v (X.eR a)
  set f : Fin D.R.rS → Fin X.B.I.n → ℂ := fun a => rv X.B.I v (X.fR a)
  set z := rv X.B.I v (X.zR u)
  set z' := rv X.B.I v (X.zR u')
  have hfr := HermitianSumRootCoordinateFrames.FrameAtV_holds D X u v
  have hfr' := HermitianSumRootCoordinateFrames.FrameAtV_holds D X u' v
  have hfe : ∀ a b, hJ ε (f a) (e b) = if a = b then 1 else 0 := hfr.2.2.2.1
  obtain ⟨hPg, sPg⟩ := frameMat_spec ε e f z hfe (uMat (g v)) (hg v)
  obtain ⟨hPg', sPg'⟩ := frameMat_spec ε e f z' hfe (uMat (g' v)) (hg' v)
  set Pg := frameMat ε e f z (uMat (g v)) with hPgdef
  set Pg' := frameMat ε e f z' (uMat (g' v)) with hPg'def
  have hrc : ∀ a, rootCoord ε e f z (uMat (g v)) a = Pg a.succ a.castSucc := fun a =>
    HermitianSumRootCoordinateFrames.RootCoordFrame_holds _ _ ε e f z hfe (fun a => (hfr.2.2.2.2.1 a).2) _ _ sPg a
  have hrc' : ∀ a, rootCoord ε e f z' (uMat (g' v)) a = Pg' a.succ a.castSucc := fun a =>
    HermitianSumRootCoordinateFrames.RootCoordFrame_holds _ _ ε e f z' hfe (fun a => (hfr'.2.2.2.2.1 a).2) _ _ sPg' a
  have h4 := HermitianSumRootCoordinateFrames.ZhatNAct_holds _ _ ε (fam e z) (fam e z') (uMat (g v)) (uMat (g⁻¹ v)) (uMat (g' v))
    (uMat (γ v)) Pg Pg' (Formalism.L2.SG.RealObj.InfCut.uMat_inv_mul' (g v)) (hJ_map _ (g v).2) sPg sPg'
  have hγw : γw = g⁻¹ * γ * g' := by rw [hdec]; group
  have hu : uMat (g⁻¹ v) * uMat (γ v) * uMat (g' v) = uMat (γw v) := by
    rw [hγw]; simp only [uMat, Pi.mul_apply, Subgroup.coe_mul, Units.val_mul]
  rw [hu] at h4
  have hw := hPt v
  have hz := hZ v
  rw [FormRegularity.zx_eq, FormRegularity.zhatO_eq] at hw hz
  rw [h4] at hw
  set ψ : D.host.E →+* ℂ := (X.B.I.φ v).comp X.ιE.symm.toRingHom with hψ
  set Zγ := Zhat ε (fam e z) (fam e z') (uMat (γ v))
  have hz' : Zγ * FormRegularity.sgn D.R.rS = L.map ψ * ptMat (mapPt ψ w) * U.map ψ := by
    rw [ptMat_mapPt, ← Matrix.map_mul, ← Matrix.map_mul]
    exact hz
  have hw' : (Pg.map star * L.map ψ) * ptMat (mapPt ψ w) * (U.map ψ * (FormRegularity.sgn D.R.rS * Pg'ᵀ * FormRegularity.sgn D.R.rS)) =
      1 * ptMat (mapPt ψ w) * 1 := by
    rw [Matrix.one_mul, Matrix.mul_one]
    have hC : ptMat (mapPt ψ w) = ptC X v w := ptMat_mapPt ψ w
    conv_rhs => rw [hC, ← hw]
    calc (Pg.map star * L.map ψ) * ptMat (mapPt ψ w) * (U.map ψ * (FormRegularity.sgn D.R.rS * Pg'ᵀ * FormRegularity.sgn D.R.rS))
        = Pg.map star * (L.map ψ * ptMat (mapPt ψ w) * U.map ψ) * (FormRegularity.sgn D.R.rS * Pg'ᵀ * FormRegularity.sgn D.R.rS) := by
          simp only [Matrix.mul_assoc]
      _ = Pg.map star * (Zγ * FormRegularity.sgn D.R.rS) * (FormRegularity.sgn D.R.rS * Pg'ᵀ * FormRegularity.sgn D.R.rS) := by rw [hz']
      _ = Pg.map star * Zγ * Pg'ᵀ * FormRegularity.sgn D.R.rS := by
          calc _ = Pg.map star * Zγ * (FormRegularity.sgn D.R.rS * FormRegularity.sgn D.R.rS) * Pg'ᵀ * FormRegularity.sgn D.R.rS := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [FormRegularity.sgn_sq, Matrix.mul_one]
  have hLo := Formalism.MainNotions.BridgeLemma.bru_lo_mul (FormRegularity.isLoUni_star hPg) (FormRegularity.isLoUni_map ψ hL)
  have hUp := Formalism.MainNotions.BridgeLemma.bru_up_mul (FormRegularity.isUpUni_map ψ hU) (isUpUni_sgnT hPg')
  have hds := decompSimpleF (mapPt ψ w) hLo hUp isLoUni_one isUpUni_one hw'
  rw [sgLoF_mul (FormRegularity.isLoUni_star hPg) (FormRegularity.isLoUni_map ψ hL),
    sgUpF_mul (FormRegularity.isUpUni_map ψ hU) (isUpUni_sgnT hPg'), sgLoF_one, sgUpF_one, sgLoF_map, sgUpF_map] at hds
  have e1 : sgLoF (Pg.map star) = ∑ a, star (rootCoord ε e f z (uMat (g v)) a) := by
    rw [sgLoF_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, hrc]
  have e2 : sgUpF (FormRegularity.sgn D.R.rS * Pg'ᵀ * FormRegularity.sgn D.R.rS) = -∑ a, rootCoord ε e f z' (uMat (g' v)) a := by
    rw [sgUpF_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [FormRegularity.sgn, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
    rw [hrc']
    linear_combination (Pg' a.succ a.castSucc) * FormRegularity.sgn_adj a
  rw [e1, e2] at hds
  have hψy : ψ (Formalism.L2.SG.PairVal.sgLo L) + ψ (Formalism.L2.SG.PairVal.sgUp U) =
      X.B.I.φ v (X.ιE.symm (Formalism.L2.SG.PairVal.sgLo L + Formalism.L2.SG.PairVal.sgUp U)) := by
    rw [← map_add]; rfl
  linear_combination hds - hψy
end Formalism.L2.SG.RealObj.RealPhaseFrames
