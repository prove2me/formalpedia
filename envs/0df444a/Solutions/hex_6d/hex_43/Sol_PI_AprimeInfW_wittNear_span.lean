-- Prove2me | solution 1 for PI.AprimeInfW.wittNear_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:53:49.748184+00:00
-- url     : https://prove2.me/submissions/262b541f-b931-4144-bd41-080c08eeb874

import Mathlib
import Definitions.hex_8e.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacOneOfCharts
import Definitions.hex_f1.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SqChartCore
import Definitions.hex_5f.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DetNZHolds
import Definitions.hex_07.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibInv
import Definitions.hex_99.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_WittNr
import Theorems.hex_3d.hex_11.Thm_PI_AprimeInfW_witt_span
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
import Theorems.hex_d3.hex_46.Thm_PI_AprimeInfW_detNZ_holds
import Theorems.hex_b0.hex_7b.Thm_PI_AprimeInfW_fd_of
import Theorems.hex_4b.hex_5b.Thm_PI_AprimeInfW_gramR_ratTup
import Theorems.hex_6f.hex_a2.Thm_PI_AprimeInfW_sq_gramR_mat
import Theorems.hex_31.hex_5c.Thm_PI_AprimeInfW_sq_gramR_rmul
import Theorems.hex_4e.hex_34.Thm_PI_AprimeInfW_sq_sig_inv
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
open PI PI.AprimeInfW
open Matrix
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
namespace PI.AprimeInfW
theorem _root_.solution : WittNear := by
  intro D X u' ψ hT μinf νinf fibInf hP Ω a Ω' a₂ hC hC₂ T hTΩ hU
  haveI : FiniteDimensional X.B.I.F X.B.I.E := fd_of X
  set R := Ainf X.B.I.F
  set σ := sigR (F := X.B.I.F) (E := X.B.I.E) R X.B.I.cm.sig with hσdef
  have hσ : ∀ x, σ (σ x) = x := sq_sig_inv R X.B.I.cm.sig (sig_invI X)
  set K := JR (F := X.B.I.F) R X.B.I.J with hKdef
  have hK : Formalism.UG.cT σ K = K := by
    ext i j
    simp only [Formalism.UG.cT, Matrix.transpose_apply, Matrix.map_apply, hKdef, JR, hσdef]
    rw [← J_hermI X i j]
    simp [sigR, inclR]
  set Y : Matrix (Fin (D.R.rS + 1 + D.R.rS)) (Fin X.B.I.n) (R ⊗[X.B.I.F] X.B.I.E) := Y0 X u' with hY
  set G0 := gramE X.B.I.cm.sig X.B.I.J (tupH (frameOf X u')) with hG0
  have hdet := detNZ_holds X u' ψ hT μinf νinf fibInf hP
  have hu : IsUnit G0.det := isUnit_iff_ne_zero.2 hdet
  have hGY : Y.map σ * K * Yᵀ = G0.map (inclR R) := by
    rw [← sq_gramR_mat R X.B.I.cm.sig X.B.I.J Y K rfl]
    exact gramR_ratTup R X.B.I.cm.sig X.B.I.J (tupH (frameOf X u'))
  set Gi := G0⁻¹.map (inclR (F := X.B.I.F) (E := X.B.I.E) R) with hGi
  have hGi1 : Gi * (Y.map σ * K * Yᵀ) = 1 := by
    rw [hGY, hGi, ← Matrix.map_mul, Matrix.nonsing_inv_mul G0 hu, Matrix.map_one _ (map_zero _) (map_one _)]
  have hGi2 : (Y.map σ * K * Yᵀ) * Gi = 1 := by
    rw [hGY, hGi, ← Matrix.map_mul, Matrix.mul_nonsing_inv G0 hu, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨w, hw⟩ := hU
  set e : Matrix (Fin (D.R.rS + 1 + D.R.rS)) (Fin (D.R.rS + 1 + D.R.rS)) (R ⊗[X.B.I.F] X.B.I.E) :=
    a T * (↑w⁻¹ : MfI X) with he_def
  have hgr : ∀ b : MfI X, gramR R X.B.I.cm.sig X.B.I.J (rmulT X b (Y0 X u')) =
      Formalism.UG.cT σ b * (Y.map σ * K * Yᵀ) * b := by
    intro b
    rw [← sq_gramR_mat R X.B.I.cm.sig X.B.I.J Y K rfl]
    exact sq_gramR_rmul R X.B.I.cm.sig X.B.I.J b Y
  have hTa : Formalism.UG.cT σ (a T) * (Y.map σ * K * Yᵀ) * a T =
      Formalism.UG.cT σ (a₂ T) * (Y.map σ * K * Yᵀ) * a₂ T := by
    rw [← hgr, ← hgr, hC.2.2.2 T hTΩ.1, hC₂.2.2.2 T hTΩ.2]
  have hww : Formalism.UG.cT σ (↑w⁻¹ : MfI X) * Formalism.UG.cT σ (↑w : MfI X) = 1 := by
    rw [← Formalism.UG.cT_mul, Units.mul_inv, Formalism.UG.cT_one]
  have he : Formalism.UG.cT σ e * (Y.map σ * K * Yᵀ) * e = Y.map σ * K * Yᵀ := by
    rw [he_def, Formalism.UG.cT_mul]
    calc Formalism.UG.cT σ (↑w⁻¹ : MfI X) * Formalism.UG.cT σ (a T) * (Y.map σ * K * Yᵀ) *
          (a T * (↑w⁻¹ : MfI X))
        = Formalism.UG.cT σ (↑w⁻¹ : MfI X) *
          (Formalism.UG.cT σ (a T) * (Y.map σ * K * Yᵀ) * a T) * (↑w⁻¹ : MfI X) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hTa, ← hw]
          simp only [← Matrix.mul_assoc]
          rw [hww, Matrix.one_mul, Matrix.mul_assoc _ (↑w : MfI X), Units.mul_inv, Matrix.mul_one]
  obtain ⟨h, h', hh1, hh2, hhu, hhY⟩ := witt_span σ hσ K hK Y Gi hGi1 hGi2 e he
  let gl : GL (Fin X.B.I.n) (R ⊗[X.B.I.F] X.B.I.E) := ⟨h, h', hh1, hh2⟩
  have hmem : gl ∈ HR R X.B.I.cm.sig X.B.I.J := hhu
  refine ⟨⟨gl, hmem⟩, ?_⟩
  have key : (a₂ T)ᵀ * Y * hᵀ = (a T)ᵀ * Y := by
    rw [Matrix.mul_assoc, hhY, ← Matrix.mul_assoc, ← Matrix.transpose_mul, he_def, Matrix.mul_assoc, ← hw,
      Units.inv_mul, Matrix.mul_one]
  funext b i
  change rmulT X (a T) (Y0 X u') b i = Matrix.mulVec h (rmulT X (a₂ T) (Y0 X u') b) i
  have k2 := congrFun (congrFun key b) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at k2
  simp only [rmulT, Matrix.mulVec, dotProduct]
  rw [← k2]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
end PI.AprimeInfW
