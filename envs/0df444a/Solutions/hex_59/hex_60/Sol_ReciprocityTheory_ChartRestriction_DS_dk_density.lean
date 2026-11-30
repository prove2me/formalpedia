-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.dk_density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:50:42.525359+00:00
-- url     : https://prove2.me/submissions/6535b6b8-7d18-41be-b014-f0b9f794baba

import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_eb.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensB
import Definitions.hex_0e.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensC
import Definitions.hex_60.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KdMeasImageProd
import Theorems.hex_7a.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_kd_volU_pos
import Theorems.hex_b4.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_continuous_kdTM
import Theorems.hex_46.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_kd_factor
import Theorems.hex_21.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_kd_meas_image_prod
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_99.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_continuous_kdF
import Theorems.hex_30.hex_a8.Thm_ReciprocityTheory_ChartRestriction_DS_exp_kdD
import Theorems.hex_af.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_kMat_eq_kdD
import Theorems.hex_4a.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_kdT_fst
import Theorems.hex_24.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_kdT_mp
import Theorems.hex_93.hex_08.Thm_ReciprocityTheory_ChartRestriction_DS_kdT_snd
import Theorems.hex_40.hex_e1.Thm_ReciprocityTheory_ChartRestriction_DS_kd_dk_eq_map
import Theorems.hex_b4.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_kd_prod_bounds
import Theorems.hex_c2.hex_75.Thm_ReciprocityTheory_ChartRestriction_DS_norm_kdCoS_le
import Theorems.hex_8d.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_unGrp_haarProb_exists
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ B : Set (KCo ε), MeasurableSet B → (∀ w ∈ B, ‖w‖ < δ) →
      dk ε {k | ∃ w ∈ B, toMK k = NormedSpace.exp (kMat w)} ≤
          ENNReal.ofReal ((1 + η) / (volU (pOf ε) * volU (qOf ε))) * volume B ∧
        ENNReal.ofReal ((1 - η) / (volU (pOf ε) * volU (qOf ε))) * volume B ≤
          dk ε {k | ∃ w ∈ B, toMK k = NormedSpace.exp (kMat w)} := by
  obtain ⟨μp, hHp, hPp⟩ := unGrp_haarProb_exists (pOf ε)
  obtain ⟨μq, hHq, hPq⟩ := unGrp_haarProb_exists (qOf ε)
  set η' : ℝ := min (η / 3) (1 / 2) with hη'def
  have hη'0 : 0 < η' := lt_min (by linarith) (by norm_num)
  have hη'1 : η' ≤ η / 3 := min_le_left _ _
  have hη'2 : η' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨rp, hrp, hip, hp⟩ := kd_factor μp η' hη'0
  obtain ⟨rq, hrq, hiq, hq⟩ := kd_factor μq η' hη'0
  refine ⟨min rp rq, lt_min hrp hrq, fun B hB hBδ => ?_⟩
  set S := {k : KG ε | ∃ w ∈ B, toMK k = NormedSpace.exp (kMat w)} with hS
  set B' : Set (UCo (pOf ε) × UCo (qOf ε)) := kdT ε '' B with hB'
  have hB'm : MeasurableSet B' := (kdT ε).measurableSet_image.2 hB
  have hvol : volume B' = volume B := by
    rw [hB', MeasurableEquiv.image_eq_preimage_symm]
    exact (MeasurePreserving.symm _ (kdT_mp ε)).measure_preimage hB.nullMeasurableSet
  have hB'U : B' ⊆ Metric.ball 0 rp ×ˢ Metric.ball 0 rq := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 := hBδ w hw
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, kdT_fst]
      exact (norm_kdCoS_le w true).trans_lt (h1.trans_le (min_le_left _ _))
    · rw [Metric.mem_ball, dist_zero_right, kdT_snd]
      exact (norm_kdCoS_le w false).trans_lt (h1.trans_le (min_le_right _ _))
  have hpre : (kdPsi ε) ⁻¹' S = Prod.map kdTM kdTM ⁻¹' (Prod.map (kdF (pOf ε)) (kdF (qOf ε)) '' B') := by
    ext x
    simp only [Set.mem_preimage, hS, Set.mem_ofPred_eq, Set.mem_image, hB']
    constructor
    · rintro ⟨w, hw, he⟩
      rw [toMK_kdPsi, kMat_eq_kdD, exp_kdD] at he
      have he' := kdD_injective ε he
      refine ⟨kdT ε w, ⟨w, hw, rfl⟩, Prod.ext ?_ ?_⟩
      · show Matrix.of.symm (NormedSpace.exp (skMat (kdT ε w).1)) = Matrix.of.symm (toM x.1)
        rw [kdT_fst]; exact congrArg _ (congrFun he' true).symm
      · show Matrix.of.symm (NormedSpace.exp (skMat (kdT ε w).2)) = Matrix.of.symm (toM x.2)
        rw [kdT_snd]; exact congrArg _ (congrFun he' false).symm
    · rintro ⟨z, ⟨w, hw, rfl⟩, hz⟩
      refine ⟨w, hw, ?_⟩
      have h1 : Matrix.of.symm (NormedSpace.exp (skMat (kdT ε w).1)) = Matrix.of.symm (toM x.1) :=
        congrArg Prod.fst hz
      have h2 : Matrix.of.symm (NormedSpace.exp (skMat (kdT ε w).2)) = Matrix.of.symm (toM x.2) :=
        congrArg Prod.snd hz
      rw [kdT_fst] at h1
      rw [kdT_snd] at h2
      rw [toMK_kdPsi, kMat_eq_kdD, exp_kdD]
      congr 1
      funext s
      cases s
      · exact (Matrix.of.symm.injective h2).symm
      · exact (Matrix.of.symm.injective h1).symm
  have hYm : MeasurableSet (Prod.map (kdF (pOf ε)) (kdF (qOf ε)) '' B') :=
    kd_meas_image_prod hB'm (continuous_kdF.prodMap continuous_kdF).continuousOn
      ((hip.prodMap hiq).mono hB'U)
  have hdk : dk ε S = ((μp.map kdTM).prod (μq.map kdTM)) (Prod.map (kdF (pOf ε)) (kdF (qOf ε)) '' B') := by
    rw [kd_dk_eq_map ε μp μq]
    have hc : (⇑(kdPsi ε)) = ⇑(kdHomeo ε).toMeasurableEquiv := rfl
    rw [hc, MeasurableEquiv.map_apply, ← hc, hpre,
      Measure.map_prod_map _ _ continuous_kdTM.measurable continuous_kdTM.measurable,
      Measure.map_apply (continuous_kdTM.measurable.prodMap continuous_kdTM.measurable) hYm]
  obtain ⟨hup, hlo⟩ := kd_prod_bounds (m₁ := μp.map kdTM) (m₂ := μq.map kdTM) volume volume
    Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet continuous_kdF.continuousOn
    continuous_kdF.continuousOn hip hiq _ _ _ _ hp hq hB'm hB'U
  have hvp := kd_volU_pos (pOf ε)
  have hvq := kd_volU_pos (qOf ε)
  have hpq : 0 < volU (pOf ε) * volU (qOf ε) := mul_pos hvp hvq
  have hvol' : (volume.prod volume) B' = volume B := hvol
  rw [hvol'] at hup hlo
  rw [hdk]
  have hcu : ENNReal.ofReal ((1 + η') / volU (pOf ε)) * ENNReal.ofReal ((1 + η') / volU (qOf ε)) ≤
      ENNReal.ofReal ((1 + η) / (volU (pOf ε) * volU (qOf ε))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_right (by nlinarith) hpq.le
  have hcl : ENNReal.ofReal ((1 - η) / (volU (pOf ε) * volU (qOf ε))) ≤
      ENNReal.ofReal ((1 - η') / volU (pOf ε)) * ENNReal.ofReal ((1 - η') / volU (qOf ε)) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) hvp.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_right (by nlinarith) hpq.le
  exact ⟨hup.trans (by gcongr), le_trans (by gcongr) hlo⟩
end ReciprocityTheory.ChartRestriction.DS
