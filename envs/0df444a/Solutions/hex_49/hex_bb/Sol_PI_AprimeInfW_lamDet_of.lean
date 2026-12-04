-- Prove2me | solution 1 for PI.AprimeInfW.lamDet_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:40:15.552806+00:00
-- url     : https://prove2.me/submissions/7a4a715e-8bb7-42ec-a89e-44f5023b2331

import Mathlib
import Definitions.hex_14.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_LamCut
import Definitions.hex_8d.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PolarMapContDiffAtBase
import Definitions.hex_c9.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GoodChartExOfWitt
import Definitions.hex_25.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_MatNDHHolds
import Definitions.hex_3c.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_LamDer
import Theorems.hex_f3.hex_24.Thm_PI_AprimeInfW_reimV_add
import Theorems.hex_d8.hex_49.Thm_PI_AprimeInfW_reimV_smul
import Theorems.hex_08.hex_d0.Thm_PI_AprimeInfW_map_inv_of_det
import Theorems.hex_30.hex_d0.Thm_PI_AprimeInfW_gram_betaV
import Theorems.hex_77.hex_eb.Thm_PI_AprimeInfW_map_symm_of_map
import Theorems.hex_5d.hex_7b.Thm_PI_AprimeInfW_add_zero_of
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
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_f1.hex_62.Thm_PI_AprimeInfT_borelSpace_tup
import Theorems.hex_06.hex_a9.Thm_PI_AprimeInfW_betaV_rmul
import Theorems.hex_e9.hex_0d.Thm_PI_AprimeInfW_densMu_holds
import Theorems.hex_d3.hex_46.Thm_PI_AprimeInfW_detNZ_holds
import Theorems.hex_f5.hex_61.Thm_PI_AprimeInfW_dimNK_holds
import Theorems.hex_b0.hex_7b.Thm_PI_AprimeInfW_fd_of
import Theorems.hex_82.hex_98.Thm_PI_AprimeInfW_matNDH_holds
import Theorems.hex_80.hex_48.Thm_PI_AprimeInfW_thetaInf_inclR
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open MeasureTheory Topology Filter Metric NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal Formalism.MainNotions.S Formalism.L2.SG.AdBridge
open scoped TensorProduct Matrix
namespace PI.AprimeInfW
theorem _root_.solution (hB : BetaIso) (hM : MuBridge) (hN : NuBridge) (hD : DKForm) (hR : RowsZ) (hDet : DetT)
    (hP : PlaceJacAll) : LamDet := by
  intro D X u' ψ hT μinf νinf fibInf hPH η _ eH cν hadd hν hb c S ι _ L hc hL
  classical
  haveI : FiniteDimensional X.B.I.F X.B.I.E := fd_of X
  haveI : BorelSpace (TupI X) :=
    PI.AprimeInfT.borelSpace_tup (F := X.B.I.F) (E := X.B.I.E) (Ainf X.B.I.F) (D.R.rS + 1 + D.R.rS)
  haveI : BorelSpace (HmI X) := ⟨rfl⟩
  obtain ⟨Bc, hBc⟩ := hB X
  obtain ⟨κ, _, Hh, Tc, hH1, hH2, hH3, hTcadd, hHθ, hνT⟩ := hN X u' ψ hT μinf νinf fibInf hPH
  have hμT := densMu_holds X u' ψ hT μinf νinf fibInf hPH
  have hμB := hM X u' ψ hT μinf νinf fibInf hPH
  set s := Real.sqrt |(matI X).det| with hs
  set N := X.B.I.n * (D.R.rS + 1 + D.R.rS) * Fintype.card (InfinitePlace X.B.I.F) with hNdef
  set w : InfinitePlace X.B.I.F → Matrix (Fin X.B.I.n) (Fin (D.R.rS + 1 + D.R.rS)) ℂ :=
    fun v => uMat (c v)⁻¹ * betaV X v (Y0 X u') with hw
  have hcinv : ∀ v, (uMat (c v)⁻¹)ᴴ * Formalism.REAL.Jm (X.B.I.ε v) * uMat (c v)⁻¹ = Formalism.REAL.Jm (X.B.I.ε v) :=
    fun v => ((c v)⁻¹).2
  have hcu : ∀ v, (uMat (c v))ᴴ * Formalism.REAL.Jm (X.B.I.ε v) * uMat (c v) = Formalism.REAL.Jm (X.B.I.ε v) :=
    fun v => (c v).2
  have hcc : ∀ v, uMat (c v) * uMat (c v)⁻¹ = 1 := fun v => by simp [uMat]
  have hG : ∀ v, (w v)ᴴ * Formalism.REAL.Jm (X.B.I.ε v) * w v =
      (gramE X.B.I.cm.sig X.B.I.J (tupH (frameOf X u'))).map (X.B.I.φ v) := by
    intro v
    rw [← gram_betaV]
    simp only [hw, Matrix.conjTranspose_mul]
    calc (betaV X v (Y0 X u'))ᴴ * (uMat (c v)⁻¹)ᴴ * Formalism.REAL.Jm (X.B.I.ε v) * (uMat (c v)⁻¹ * betaV X v (Y0 X u'))
        = (betaV X v (Y0 X u'))ᴴ * ((uMat (c v)⁻¹)ᴴ * Formalism.REAL.Jm (X.B.I.ε v) * uMat (c v)⁻¹) *
            betaV X v (Y0 X u') := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hcinv]
  have hdet := detNZ_holds X u' ψ hT μinf νinf fibInf hPH
  have hmd : ∀ v, ((gramE X.B.I.cm.sig X.B.I.J (tupH (frameOf X u'))).map (X.B.I.φ v)).det =
      X.B.I.φ v (gramE X.B.I.cm.sig X.B.I.J (tupH (frameOf X u'))).det := fun v => (RingHom.map_det _ _).symm
  have hGdet : ∀ v, ((w v)ᴴ * Formalism.REAL.Jm (X.B.I.ε v) * w v).det ≠ 0 := by
    intro v; rw [hG, hmd]; exact (map_ne_zero _).2 hdet
  have hGnorm : ∀ v, ‖((w v)ᴴ * Formalism.REAL.Jm (X.B.I.ε v) * w v).det‖ = Tw u' := by
    intro v; rw [hG, hmd]; exact hDet X u' ψ hT μinf νinf fibInf hPH v
  obtain ⟨Fe, hFe, hvolF⟩ := hP (InfinitePlace X.B.I.F) X.B.I.n (D.R.rS + 1 + D.R.rS) X.B.I.ε S w
    (fun v => uMat (c v)) L Hh (fun v => by rw [(hc.1 v).1]; exact dimNK_holds X)
    (hR X u' ψ hT μinf νinf fibInf hPH hb c S hc) hGdet hcu (fun x v => hL.1 x v) hL.2.1 hL.2.2 hH1 hH2 hH3

  have hEs : ∀ x y, eH.symm (x + y) = eH.symm x + eH.symm y := by
    intro x y; apply eH.injective; rw [hadd]; simp
  have hTs : ∀ x y, Tc.symm (x + y) = Tc.symm x + Tc.symm y := by
    intro x y; apply Tc.injective; rw [hTcadd]; simp
  let Th0 : EuclideanSpace ℝ η →+ EuclideanSpace ℝ κ :=
    { toFun := fun t => Tc (eH.symm t)
      map_zero' := by rw [add_zero_of _ hEs, add_zero_of _ hTcadd]
      map_add' := fun x y => by rw [hEs, hTcadd] }
  let Ti0 : EuclideanSpace ℝ κ →+ EuclideanSpace ℝ η :=
    { toFun := fun t => eH (Tc.symm t)
      map_zero' := by rw [add_zero_of _ hTs, add_zero_of _ hadd]
      map_add' := fun x y => by rw [hTs, hadd] }
  let Th : EuclideanSpace ℝ η ≃L[ℝ] EuclideanSpace ℝ κ :=
    ContinuousLinearEquiv.equivOfInverse (Th0.toRealLinearMap (Tc.continuous.comp eH.symm.continuous))
      (Ti0.toRealLinearMap (eH.continuous.comp Tc.symm.continuous))
      (fun t => by simp [Th0, Ti0]) (fun t => by simp [Th0, Ti0])
  have hThe : ∀ t, Th t = Tc (eH.symm t) := fun t => rfl
  have hvolT : (volume : Measure (EuclideanSpace ℝ η)).map Th = (ENNReal.ofReal cν)⁻¹ • volume := by
    have h1 : νinf.map Tc = (νinf.map eH).map Th := by
      rw [Measure.map_map Th.continuous.measurable eH.continuous.measurable]
      congr 1
      funext S'
      simp [hThe]
    rw [hνT, hν, Measure.map_smul] at h1
    have hc0 : ENNReal.ofReal cν ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at h1
      exact (NeZero.ne (volume : Measure (EuclideanSpace ℝ κ))) h1
    rw [h1, smul_smul, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_smul]
  have hcν : 0 < cν := by
    by_contra hneg
    push_neg at hneg
    have h1 : νinf.map Tc = (νinf.map eH).map Th := by
      rw [Measure.map_map Th.continuous.measurable eH.continuous.measurable]
      congr 1
      funext S'
      simp [hThe]
    rw [hνT, hν, ENNReal.ofReal_of_nonpos hneg, zero_smul, Measure.map_zero] at h1
    exact (NeZero.ne (volume : Measure (EuclideanSpace ℝ κ))) h1
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (matNDH_holds X u' ψ hT μinf νinf fibInf hPH))
  have hvolB : (volume : Measure (EuclideanSpace ℝ (KapI X))).map Bc =
      ((ENNReal.ofReal s)⁻¹ * ENNReal.ofReal (2 ^ N)) • volume := by
    have h2 : μinf.map (fun Y => reimV (fun v => betaV X v Y)) = (μinf.map (tupCoord X)).map Bc := by
      rw [Measure.map_map Bc.continuous.measurable (tupCoord X).continuous.measurable]
      congr 1
      funext Y
      exact (hBc Y).symm
    rw [hμB, hμT, Measure.map_smul] at h2
    have hs0' : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs0).ne'
    calc (volume : Measure (EuclideanSpace ℝ (KapI X))).map Bc
        = (ENNReal.ofReal s)⁻¹ • (ENNReal.ofReal s • (volume : Measure (EuclideanSpace ℝ (KapI X))).map Bc) := by
          rw [smul_smul, ENNReal.inv_mul_cancel hs0' ENNReal.ofReal_ne_top, one_smul]
      _ = _ := by rw [← h2, smul_smul]

  let Φ : (EuclideanSpace ℝ ι × EuclideanSpace ℝ η) ≃L[ℝ] EuclideanSpace ℝ (KapI X) :=
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)).prodCongr Th).trans (Fe.trans Bc.symm)
  have hΦ : ∀ z, Φ z = Bc.symm (Fe (z.1, Th z.2)) := fun z => rfl
  have hTinv : ∀ v, (TinvI X u').map (PI.AprimeInfU.thetaInf X v) =
      ((w v)ᴴ * Formalism.REAL.Jm (X.B.I.ε v) * w v)⁻¹ := by
    intro v
    rw [hG, ← map_inv_of_det _ _ hdet]
    ext i j
    simp only [TinvI, Matrix.map_apply]
    exact thetaInf_inclR X v _
  refine ⟨Φ, fun z => ?_, ?_⟩
  · apply Bc.injective
    rw [hΦ, ContinuousLinearEquiv.apply_symm_apply, hFe]
    unfold LamMap
    rw [map_add, map_smul]
    have e1 : Bc (fderiv ℝ (KapOrb X u' (kap0 X hb c L)) 0 z.1) =
        reimV (fun v => uMat (c v) * L z.1 v * uMat (c v)⁻¹ * betaV X v (Y0 X u')) := by
      rw [← (tupCoord X).apply_symm_apply (fderiv ℝ (KapOrb X u' (kap0 X hb c L)) 0 z.1), hBc]
      congr 1
      funext v
      exact hD X u' ψ hT μinf νinf fibInf hPH hb c S L hc hL z.1 v
    have e2 : Bc (tupCoord X (rmulT X (TinvI X u' * ((eH.symm z.2 : HmI X) : Matrix _ _ _)) (Y0 X u'))) =
        reimV (fun v => betaV X v (Y0 X u') * ((w v)ᴴ * Formalism.REAL.Jm (X.B.I.ε v) * w v)⁻¹ * Hh (Th z.2) v) := by
      rw [hBc]
      congr 1
      funext v
      rw [betaV_rmul, Matrix.map_mul, hTinv, hThe, hHθ]
      simp only [Matrix.mul_assoc]
    rw [e1, e2, ← reimV_smul, ← reimV_add]
    congr 1
    funext v
    simp only [hw, Matrix.mul_add, Matrix.mul_smul, Pi.add_apply]
    congr 1
    · simp only [Matrix.mul_assoc]
    · rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; ring]
      congr 1
      simp only [← Matrix.mul_assoc, hcc, Matrix.one_mul]
  ·
    have hTw : (0 : ℝ) < Tw u' := by
      unfold Tw
      exact_mod_cast (D.mem u').A.T_prime.pos
    set DP := ∏ v, (2 : ℝ) ^ (X.B.I.n * (D.R.rS + 1 + D.R.rS)) /
      ‖((w v)ᴴ * Formalism.REAL.Jm (X.B.I.ε v) * w v).det‖ ^ (S v).card with hDP
    have hDP' : DP = ((2 : ℝ) ^ (X.B.I.n * (D.R.rS + 1 + D.R.rS)) / Tw u' ^ D.R.k) ^
        Fintype.card (InfinitePlace X.B.I.F) := by
      rw [hDP, ← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [hGnorm v, (hc.1 v).1]
    have hDPpos : 0 < DP := by rw [hDP']; positivity
    have hN2 : (0 : ℝ) < 2 ^ N := by positivity
    set Dv := s * DP / (cν * 2 ^ N) with hDv
    have hDvpos : 0 < Dv := by positivity
    refine ⟨Dv, hDvpos, ?_, ?_⟩
    ·
      have hP1 : (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ η)).map
          ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)).prodCongr Th) =
          (ENNReal.ofReal cν)⁻¹ • (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) := by
        rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
        have e : (((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)).prodCongr Th :
            EuclideanSpace ℝ ι × EuclideanSpace ℝ η → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) = Prod.map id Th := by
          funext z; rfl
        rw [e, ← Measure.map_prod_map _ _ measurable_id Th.continuous.measurable, Measure.map_id, hvolT,
          Measure.prod_smul_right]
      have ha0 : (ENNReal.ofReal s)⁻¹ * ENNReal.ofReal (2 ^ N) ≠ 0 :=
        mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (ENNReal.ofReal_pos.2 hN2).ne'
      have hat : (ENNReal.ofReal s)⁻¹ * ENNReal.ofReal (2 ^ N) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hs0).ne') ENNReal.ofReal_ne_top
      have hB2 := map_symm_of_map _ _ Bc _ ha0 hat hvolB
      have e2 : (Φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ η → EuclideanSpace ℝ (KapI X)) =
          Bc.symm ∘ Fe ∘ ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)).prodCongr Th) := by
        funext z; rfl
      rw [e2, ← Measure.map_map Bc.symm.continuous.measurable (Fe.continuous.measurable.comp
          ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)).prodCongr Th).continuous.measurable),
        ← Measure.map_map Fe.continuous.measurable
          ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)).prodCongr Th).continuous.measurable,
        hP1, Measure.map_smul, hvolF, Measure.map_smul, Measure.map_smul, hB2, smul_smul, smul_smul]
      congr 1
      have h1 : (0 : ℝ) < s⁻¹ * 2 ^ N := by positivity
      have h2 : (0 : ℝ) ≤ cν⁻¹ * DP := by positivity
      rw [← ENNReal.ofReal_inv_of_pos hcν, ← ENNReal.ofReal_inv_of_pos hs0, ← ENNReal.ofReal_mul (inv_nonneg.2 hs0.le),
        ← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_mul (inv_nonneg.2 hcν.le), ← ENNReal.ofReal_mul h2]
      congr 1
      rw [hDv]
      field_simp
    ·
      rw [hDv, hDP']
      show s / (s * (((2 : ℝ) ^ (X.B.I.n * (D.R.rS + 1 + D.R.rS)) / Tw u' ^ D.R.k) ^
        Fintype.card (InfinitePlace X.B.I.F)) / (cν * 2 ^ N) * cν) = Tw u' ^ (D.R.k * Fintype.card (InfinitePlace X.B.I.F))
      rw [hNdef, pow_mul, pow_mul, div_pow]
      have hb : (0 : ℝ) < (Tw u' ^ D.R.k) ^ Fintype.card (InfinitePlace X.B.I.F) := by positivity
      have ha : (0 : ℝ) < ((2 : ℝ) ^ (X.B.I.n * (D.R.rS + 1 + D.R.rS))) ^ Fintype.card (InfinitePlace X.B.I.F) := by
        positivity
      field_simp
      ring
end PI.AprimeInfW
