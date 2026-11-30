-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.th_reduce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:23:08.954545+00:00
-- url     : https://prove2.me/submissions/fed1577d-fed4-4389-a5f6-1cb6410fe5fb

import Definitions.hex_c6.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralExpRename
import Definitions.hex_56.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SubstitutionOfVariables
import Theorems.hex_52.hex_17.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_lX_const
import Theorems.hex_80.hex_e1.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_eq
import Theorems.hex_0e.hex_e9.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParamK_map
import Theorems.hex_4b.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_tOf_const
import Theorems.hex_cd.hex_5e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_subst_log
import Theorems.hex_06.hex_b8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_const
import Theorems.hex_9c.hex_52.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_sub
import Theorems.hex_eb.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_neg
import Theorems.hex_70.hex_a8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_sum
import Theorems.hex_81.hex_2e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_sub
import Theorems.hex_c6.hex_fa.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_const
import Theorems.hex_32.hex_81.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_inParam_ren
import Theorems.hex_7d.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_substitution_of_variables
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_9e.hex_1d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_psubst
import Theorems.hex_ab.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_subst
import Theorems.hex_de.hex_72.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_W_mem_Rp
import Theorems.hex_cc.hex_7b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_expK_add
import Theorems.hex_52.hex_65.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_exp_neg_integral
import Theorems.hex_e1.hex_a7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_integralExp_add
import Theorems.hex_8e.hex_04.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_integralExp_rename
import Theorems.hex_51.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_integralExp_sum
import Theorems.hex_df.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_map_expK
import Theorems.hex_0b.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_subst_expK
import Theorems.hex_82.hex_7b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vp_mem_Rp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_75.hex_8a.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_charZero_K__9d0b17a94d72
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser')
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {E τ : Type} [Fintype E] (be : MvPowerSeries (Fin 2) (K0 p))
    (hbe0 : MvPowerSeries.constantCoeff be = 0) (c c' : K0 p)
    (hG0 : MvPowerSeries.constantCoeff (Gser p c c') = 0) (hβ : E → E0 p (inParam p be - Gser p c c'))
    (Ph : MvPowerSeries (E ⊕ E) (K0 p))
    (hPh : Simeq p Ph (∑ e : E, sub2 p be (MvPowerSeries.X (Sum.inl e)) (MvPowerSeries.X (Sum.inr e))))
    (K' : Type) [Field K'] [Algebra (K0 p) K'] (vp : K') (μ : PowerSeries K')
    (h0 : PowerSeries.constantCoeff μ = 0) (hμ : ∀ n, PowerSeries.coeff n μ ∈ Rp p K' vp)
    (h1 : (PowerSeries.subst μ (lamF p vp) : PowerSeries K') = PowerSeries.X)
    (L : E ⊕ E → MvPowerSeries τ K') (hL0 : ∀ i, MvPowerSeries.constantCoeff (L i) = 0)
    (hL : ∀ i, IntR (Rp p K' vp) (L i)) :
    ∃ V' : MvPowerSeries τ K', IntR (Rp p K' vp) V' ∧
      MvPowerSeries.subst (fun i => MvPowerSeries.C vp * L i)
          (MvPowerSeries.map (algebraMap (K0 p) K') (expS p (-Ph))) =
        MvPowerSeries.subst (tOf vp μ L) (expK (-(MvPowerSeries.map (algebraMap (K0 p) K') (Gt p E c c')))) * V' := by
  have hcz := charZero_K' p (K0 p)
  obtain ⟨hc0, h, hh0, hE⟩ := hPh
  have hPsi0 : MvPowerSeries.constantCoeff
      (∑ e : E, sub2 p be (MvPowerSeries.X (Sum.inl e)) (MvPowerSeries.X (Sum.inr e)) :
        MvPowerSeries (E ⊕ E) (K0 p)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun e _ => by rw [substitution_of_variables]; exact th_ren_const _ hbe0
  have hPh0 : MvPowerSeries.constantCoeff Ph = 0 := by
    rw [map_sub, hPsi0, sub_zero] at hc0
    exact hc0
  have hGt0 : MvPowerSeries.constantCoeff (Gt p E c c') = 0 := by
    unfold Gt
    rw [map_sum]
    exact Finset.sum_eq_zero fun e _ => th_ren_const _ hG0
  have hδ : E0 p (inParam p Ph - Gt p E c c') := by
    have e : inParam p Ph - Gt p E c c' =
        inParam p (Ph - ∑ e : E, sub2 p be (MvPowerSeries.X (Sum.inl e)) (MvPowerSeries.X (Sum.inr e))) +
          ∑ e : E, ren ![Sum.inl e, Sum.inr e] (inParam p be - Gser p c c') := by
      rw [th_inParam_sub, th_inParam_sum]
      simp only [substitution_of_variables, th_inParam_ren, th_ren_sub, Finset.sum_sub_distrib, Gt]
      ring
    rw [e]
    exact integralExp_add p ⟨th_inParam_const p hc0, h, hh0, hE⟩ (integralExp_sum p _ _ fun e _ => integralExp_rename p _ (hβ e))
  obtain ⟨w, hw⟩ := exp_neg_integral p hδ
  have ht0 := th_tOf_const vp μ h0 L hL0
  have htI : ∀ i, IntR (Rp p K' vp) (tOf vp μ L i) := fun i => IntR_psubst (hL0 i) (hL i) fun n => by
    rw [PowerSeries.coeff_C_mul]
    exact (Rp p K' vp).mul_mem (vp_mem_Rp p K' vp) (hμ n)
  refine ⟨MvPowerSeries.subst (tOf vp μ L) (MvPowerSeries.map (algebraMap (K0 p) K')
    (MvPowerSeries.map (algebraMap (WW p) (K0 p)) w)), IntR_subst _ ht0 htI fun n => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
    exact W_mem_Rp p K' vp _
  · have e1 : inParam p (expS p (-Ph)) = expK (-(Gt p E c c')) * expK (-(inParam p Ph - Gt p E c c')) := by
      have : inParam p (expS p (-Ph)) = expK (inParam p (-Ph)) := by
        unfold inParam
        exact th_subst_expK _ (fun i => by
          have := th_lX_const p (K0 p) i
          rwa [Algebra.algebraMap_self, PowerSeries.map_id] at this) (by rw [map_neg, hPh0, neg_zero])
      rw [this, ← expK_add (by rw [map_neg, hGt0, neg_zero]) (by rw [map_neg, hδ.1, neg_zero]), th_inParam_neg]
      congr 1
      ring
    rw [th_subst_log p K' vp μ h0 h1 L hL0, th_inParamK_map p (K0 p) K', ← th_inParam_eq, e1, hw, map_mul,
      th_map_expK, map_neg, MvPowerSeries.subst_mul (MvPowerSeries.hasSubst_of_constantCoeff_zero ht0)]
end Formalism.MainNotions.FormalGroupSystem.Pf
