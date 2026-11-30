-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.transC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:39:39.342666+00:00
-- url     : https://prove2.me/submissions/2c1f7e97-d079-487e-98fb-962578b4af61

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Theorems.hex_4f.hex_5f.Thm_Formalism_MainNotions_S_Gauge_isOpen_sOne
import Theorems.hex_60.hex_0d.Thm_Formalism_MainNotions_S_Gauge_zero_mem_sOne
import Theorems.hex_af.hex_75.Thm_Formalism_MainNotions_S_Gauge_isOpen_tOne
import Theorems.hex_e4.hex_89.Thm_Formalism_MainNotions_S_Gauge_logM_exp
import Theorems.hex_60.hex_37.Thm_Formalism_MainNotions_S_Gauge_exp_mem_tOne
import Theorems.hex_d1.hex_c3.Thm_Formalism_MainNotions_S_Gauge_logM_inG
import Theorems.hex_97.hex_e4.Thm_Formalism_MainNotions_S_Gauge_cM_linT
import Theorems.hex_ee.hex_22.Thm_Formalism_MainNotions_S_Gauge_linT_cM
import Theorems.hex_5f.hex_67.Thm_Formalism_MainNotions_S_Gauge_uMat_mul
import Theorems.hex_b5.hex_ea.Thm_Formalism_MainNotions_S_Gauge_inUJ_uMat
import Theorems.hex_c4.hex_c7.Thm_Formalism_MainNotions_S_Gauge_differentiableAt_logM
import Theorems.hex_27.hex_bf.Thm_P2M_Formalism_MainNotions_S_Gauge_uMat_expC__6d44b46a7760
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_cd.hex_02.Thm_Formalism_MainNotions_S_Gauge_contDiff_expM
import Theorems.hex_00.hex_b8.Thm_Formalism_MainNotions_S_Gauge_continuous_expM
import Theorems.hex_97.hex_67.Thm_Formalism_MainNotions_S_Gauge_of_thetaExp
import Theorems.hex_9b.hex_39.Thm_Formalism_MainNotions_S_Gauge_uMat_expC
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MeasureTheory Filter Topology
open scoped ENNReal Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
open scoped Matrix.Norms.Operator
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) : TransC ε := by
  have ho : IsOpen (linT ε ⁻¹' sOne ε) := (isOpen_sOne ε).preimage (linT ε).continuous
  have h0 : (0 : EL ε) ∈ linT ε ⁻¹' sOne ε := by
    show linT ε 0 ∈ sOne ε; rw [map_zero]; exact zero_mem_sOne ε
  obtain ⟨s₀, hs₀, hball⟩ := Metric.isOpen_iff.1 ho 0 h0
  refine ⟨s₀, hs₀, fun s hs hss z => ?_⟩
  let F : EL ε → MxC n := fun t => uMat z * NormedSpace.exp (linT ε t)
  have hFc : Continuous F := continuous_const.matrix_mul (continuous_expM.comp (linT ε).continuous)
  have hFd : ∀ t, DifferentiableAt ℝ F t := fun t =>
    (((contDiff_expM (n := n)).differentiable (by simp) _).comp t (linT ε).differentiableAt).const_mul _
  have hFu : ∀ t, F t = uMat (z * expC ε t) := fun t => by rw [uMat_mul, uMat_expC']
  refine ⟨F ⁻¹' tOne ε, (isOpen_tOne ε).preimage hFc, fun t => cM ε (logM n (F t)), ?_, ?_, ?_⟩
  · intro t ht
    exact ((cM ε).differentiableAt.comp t ((differentiableAt_logM ht).comp t (hFd t))).differentiableWithinAt
  · intro t ht
    have ht' : uMat (z * expC ε t) ∈ tOne ε := by rw [← hFu]; exact ht
    have h := logM_inG ht' (inUJ_uMat _)
    show Matrix.of (thetaExp ε (cM ε (logM n (F t)))) = _
    rw [of_thetaExp, hFu, linT_cM h.1, h.2, uMat_mul, uMat_expC]
  · rintro t ht ⟨t', ht', e'⟩
    have hS : linT ε t' ∈ sOne ε := hball (Metric.ball_subset_ball hss ht')
    have hF : F t = NormedSpace.exp (linT ε t') := by rw [hFu, ← e', uMat_expC']
    refine ⟨?_, ?_⟩
    · show F t ∈ tOne ε
      rw [hF]; exact exp_mem_tOne hS
    · show cM ε (logM n (F t)) ∈ _
      rw [hF, logM_exp hS.1.1, cM_linT]; exact ht'
end Formalism.MainNotions.S.Gauge
