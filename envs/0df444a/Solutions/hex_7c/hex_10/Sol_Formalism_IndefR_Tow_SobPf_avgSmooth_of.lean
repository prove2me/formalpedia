-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.avgSmooth_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:30:44.517465+00:00
-- url     : https://prove2.me/submissions/c57287e5-14db-4db7-a779-9795e0d92e77

import Definitions.hex_96.hex_36.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ContOnPIterAvgTerm
import Definitions.hex_49.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAvg
import Theorems.hex_bd.hex_c3.Thm_Formalism_IndefR_Tow_SobPf_Avg_integrable_of_continuousOn
import Theorems.hex_1a.hex_90.Thm_Formalism_IndefR_Tow_SobPf_Avg_smoothVec_rep
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_40.hex_99.Thm_Formalism_IndefR_Tow_OrbStPf_pds_clm
import Theorems.hex_fa.hex_f9.Thm_Formalism_IndefR_Tow_OrbStPf_pds_cons
import Theorems.hex_e3.hex_7d.Thm_Formalism_IndefR_Tow_OrbStPf_pds_nil
import Theorems.hex_de.hex_0e.Thm_Formalism_IndefR_Tow_OrbStPf_word_eval
import Theorems.hex_dd.hex_b1.Thm_Formalism_IndefR_Tow_SobPf_Avg_contDiff_avgTerm
import Theorems.hex_39.hex_fe.Thm_Formalism_IndefR_Tow_SobPf_Avg_contDiff_integral_param
import Theorems.hex_eb.hex_ee.Thm_Formalism_IndefR_Tow_SobPf_Avg_contOn_pIter_avgTerm
import Theorems.hex_80.hex_6b.Thm_Formalism_IndefR_Tow_SobPf_Avg_isClosed_Kset
import Theorems.hex_b1.hex_ba.Thm_Formalism_IndefR_Tow_SobPf_Avg_isCompact_Kset
import Theorems.hex_4e.hex_d9.Thm_Formalism_IndefR_Tow_SobPf_Avg_isUnit_det_of_cartan
import Theorems.hex_a2.hex_31.Thm_Formalism_IndefR_Tow_SobPf_Avg_pIter_contOn_slice
import Theorems.hex_1d.hex_f5.Thm_Formalism_IndefR_Tow_SobPf_Avg_pds_eq_iteratedFDeriv
import Theorems.hex_a0.hex_61.Thm_Formalism_IndefR_Tow_SobPf_expS_mem_UH
import Theorems.hex_00.hex_b0.Thm_Formalism_IndefR_Tow_SobPf_one_mem_UH
import Theorems.hex_3c.hex_35.Thm_Formalism_IndefR_Tow_SobPf_smooth_oneProd
import Theorems.hex_d6.hex_95.Thm_Formalism_IndefR_Tow_SobPf_zero_mem_lieG
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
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
import Theorems.hex_1a.hex_17.Thm_P2M_Formalism_IndefR_Tow_SobPf_mul_mem_UH__1fa50cd3078f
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
attribute [local simp] Formalism.IndefR.Tow.OrbStPf.pds_cons
attribute [local simp] Formalism.IndefR.Tow.OrbStPf.pds_nil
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
open Avg
set_option maxHeartbeats 2000000
namespace Formalism.IndefR.Tow.SobPf
theorem _root_.solution (h4 : SobChart) : AvgSmooth := by
  intro n H _ _ _ G s π hs hπ μ hμ p hp w hw
  have hG := isUnit_det_of_cartan hs
  obtain ⟨hprob, hae, -, -⟩ := hμ
  have hKc := isCompact_Kset hs
  have hKm : MeasurableSet (Kset G s) := (isClosed_Kset G s).measurableSet
  have hμK : μ (Kset G s)ᶜ = 0 := ae_iff.1 hae
  have hKae : ∀ᵐ k ∂μ, k ∈ Kset G s := hae

  have hc0 : ContinuousOn (fun k : Fin n → Fin n → ℂ => p k • π (Matrix.of k) w) (Kset G s) :=
    hp.continuousOn.smul ((hπ.2.2.2 w).comp continuous_id.continuousOn fun k hk => hk.1)
  have hint := integrable_of_continuousOn hKc hKm hμK hc0

  have hmove : ∀ {d : ℕ} (Xs : Fin d → Matrix (Fin n) (Fin n) ℂ), (∀ i, Xs i ∈ lieG G) → ∀ t : Fin d → ℝ,
      π (oneProd Xs t) (∫ k, p k • π (Matrix.of k) w ∂μ) = ∫ k, avgTerm π p w Xs t k ∂μ := by
    intro d Xs hXs t
    have hO : oneProd Xs t ∈ Formalism.QuantumDeterminants.UH G := (smooth_oneProd hπ hw Xs hXs t).2
    have hc := ((π (oneProd Xs t)).restrictScalars ℝ).integral_comp_comm hint
    calc π (oneProd Xs t) (∫ k, p k • π (Matrix.of k) w ∂μ)
        = ((π (oneProd Xs t)).restrictScalars ℝ) (∫ k, p k • π (Matrix.of k) w ∂μ) := rfl
      _ = ∫ k, ((π (oneProd Xs t)).restrictScalars ℝ) (p k • π (Matrix.of k) w) ∂μ := hc.symm
      _ = ∫ k, avgTerm π p w Xs t k ∂μ := by
        refine integral_congr_ae (hKae.mono fun k hk => ?_)
        show π (oneProd Xs t) (p k • π (Matrix.of k) w) = p k • π (oneProd Xs t * Matrix.of k) w
        rw [map_smul, hπ.2.1 _ hO _ hk.1]
        rfl
  have hparam : ∀ {d : ℕ} (Xs : Fin d → Matrix (Fin n) (Fin n) ℂ), (∀ i, Xs i ∈ lieG G) →
      (∀ j : ℕ, iteratedFDeriv ℝ j (fun t => ∫ k, avgTerm π p w Xs t k ∂μ) =
        fun t => ∫ k, pIter (avgTerm π p w Xs) j t k ∂μ) ∧
      ContDiff ℝ ∞ (fun t => ∫ k, avgTerm π p w Xs t k ∂μ) := fun Xs hXs =>
    contDiff_integral_param hKc hKm hμK (fun k hk => contDiff_avgTerm hG hπ hw hXs hk.1)
      (fun j => contOn_pIter_avgTerm h4 hs hπ hw hp hXs j)

  have hv : SmoothVec (lieG G) π (∫ k, p k • π (Matrix.of k) w ∂μ) := by
    intro d Xs hXs
    show ContDiff ℝ ∞ fun t => π (oneProd Xs t) (∫ k, p k • π (Matrix.of k) w ∂μ)
    rw [funext fun t => hmove Xs hXs t]
    exact (hparam Xs hXs).2
  refine ⟨hv, fun l hl => ?_⟩

  obtain ⟨Z, L, hZ, -, hval⟩ := OrbStPf.word_eval (one_mem_UH G) (mul_mem_UH₂ G) hπ.2.1
    (fun Y hY t => expS_mem_UH hY t) l hl (zero_mem_lieG G)
  have hd0 : ∀ v' : H, SmoothVec (lieG G) π v' →
      dL π l v' = OrbStPf.pds L (fun r => π (oneProd Z r) v') 0 := by
    intro v' hv'
    have h := hval v' hv' 0
    simp only [zero_smul, NormedSpace.exp_zero, hπ.1, ContinuousLinearMap.one_apply] at h
    unfold dL
    rw [h]
    rfl
  obtain ⟨hPI, hCD⟩ := hparam Z hZ
  have hsl : ContinuousOn (fun k => pIter (avgTerm π p w Z) L.length 0 k) (Kset G s) :=
    pIter_contOn_slice (contOn_pIter_avgTerm h4 hs hπ hw hp hZ L.length) 0
  have hintP := integrable_of_continuousOn hKc hKm hμK hsl
  have e3 : ∀ k ∈ Kset G s, pIter (avgTerm π p w Z) L.length 0 k (fun i => Pi.single (L.get i) 1) =
      p k • dL π l (π (Matrix.of k) w) := by
    intro k hk
    have hk' : Matrix.of k ∈ Formalism.QuantumDeterminants.UH G := hk.1
    have hsm := smoothVec_rep hG hπ hw hk'
    unfold pIter
    rw [← pds_eq_iteratedFDeriv L (contDiff_avgTerm hG hπ hw hZ hk') 0]
    have hfun : (fun t => avgTerm π p w Z t k) =
        fun t => (p k • ContinuousLinearMap.id ℝ H) (π (oneProd Z t) (π (Matrix.of k) w)) := by
      funext t
      show p k • π (oneProd Z t * Matrix.of k) w = p k • π (oneProd Z t) (π (Matrix.of k) w)
      rw [hπ.2.1 _ (smooth_oneProd hπ hw Z hZ t).2 _ hk']
      rfl
    rw [hfun, OrbStPf.pds_clm L (p k • ContinuousLinearMap.id ℝ H)
      (f := fun t => π (oneProd Z t) (π (Matrix.of k) w)) (hsm _ Z hZ), hd0 _ hsm]
    rfl
  have hmain : dL π l (∫ k, p k • π (Matrix.of k) w ∂μ) =
      ∫ k, pIter (avgTerm π p w Z) L.length 0 k (fun i => Pi.single (L.get i) 1) ∂μ := by
    rw [hd0 _ hv]
    have e1 : (fun r => π (oneProd Z r) (∫ k, p k • π (Matrix.of k) w ∂μ)) =
        fun r => ∫ k, avgTerm π p w Z r k ∂μ := funext fun r => hmove Z hZ r
    rw [e1, pds_eq_iteratedFDeriv L hCD 0, hPI L.length]
    exact ContinuousMultilinearMap.integral_apply hintP _
  have hae3 : (fun k => pIter (avgTerm π p w Z) L.length 0 k (fun i => Pi.single (L.get i) 1)) =ᵐ[μ]
      fun k => p k • dL π l (π (Matrix.of k) w) := hKae.mono fun k hk => e3 k hk
  refine ⟨?_, ?_⟩
  · exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin L.length => Fin (l.length + 1) → ℝ) H
      (fun i => Pi.single (L.get i) 1)).integrable_comp hintP).congr hae3
  · rw [hmain]
    exact integral_congr_ae hae3
end Formalism.IndefR.Tow.SobPf
