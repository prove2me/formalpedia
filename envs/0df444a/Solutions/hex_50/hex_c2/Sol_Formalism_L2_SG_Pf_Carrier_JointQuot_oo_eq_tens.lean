-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointQuot.oo_eq_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:53:58.911597+00:00
-- url     : https://prove2.me/submissions/bb021892-2a19-4980-bc07-356fa2b8b0c3

import Mathlib
import Definitions.hex_10.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPf
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_1e.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuot
import Theorems.hex_ce.hex_93.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_integral_eq_of_quot
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e8.hex_ca.Thm_Formalism_L2_SG_TermOp_rankOneInnerOperator_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_99.hex_de.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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


section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Uniq
variable {X : Formalism.L2.SG.HidaSetting.HidaSetting D}
end Uniq
private theorem norm_tensU_eq_prod_norm (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word)
    (x : ∀ v, X.Vloc u v) : ‖X.tensU u x‖ = ∏ v, ‖x v‖ := by
  have h2 := X.tensU_inner u x x
  simp only [inner_self_eq_norm_sq_to_K] at h2
  rw [Finset.prod_pow] at h2
  have h3 : ‖X.tensU u x‖ ^ 2 = (∏ v, ‖x v‖) ^ 2 := by exact_mod_cast h2
  exact (pow_left_inj₀ (norm_nonneg _) (Finset.prod_nonneg fun v _ => norm_nonneg _) two_ne_zero).1 h3
private theorem norm_rk1_eq_mul_norm {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] (a : V) (b : V') :
    ‖TermOp.rk1 a b‖ = ‖b‖ * ‖a‖ := by
  unfold TermOp.rk1
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
private theorem eq_of_inner_tensU_eq (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word)
    (a b : X.Vpi u) (hab : ∀ z, inner ℂ (X.tensU u z) a = inner ℂ (X.tensU u z) b) : a = b := by
  have hsub : ∀ c ∈ Submodule.span ℂ (Set.range (X.tensU u)), inner ℂ c (a - b) = 0 := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, rfl⟩ := hx
      rw [inner_sub_right, hab, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul r x _ hx => rw [inner_smul_left, hx, mul_zero]
  have h0 := hsub (a - b) (by rw [X.tensU_span u]; trivial)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
private theorem tensU_eq_zero_of_apply_eq_zero (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word)
    (x : ∀ v, X.Vloc u v) (v0 : InfinitePlace X.B.I.F) (h : x v0 = 0) : X.tensU u x = 0 := by
  rw [← norm_eq_zero, norm_tensU_eq_prod_norm]
  exact Finset.prod_eq_zero (Finset.mem_univ v0) (by rw [h, norm_zero])
end Formalism.L2.SG.Pf.Carrier.JointQuot
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
theorem _root_.solution (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (γ : X.B.I.Ginf)
    (μR νq : Measure X.B.I.Ginf) (S : Set X.B.I.Ginf) (hS0 : μR Sᶜ = 0)
    (b : X.B.I.Ginf → ℝ≥0∞) (hbm : Measurable b) (hb1 : ∀ x, ∫⁻ s, b (s * x) ∂μR = 1)
    (ν : ∀ v : InfinitePlace X.B.I.F, Measure (Formalism.REAL.UJ (X.B.I.ε v))) (hσ : ∀ v, SigmaFinite (ν v))
    (hq : Formalism.L2.SG.HidaSetting.IsQuotMeasS X.B.I μR νq)
    (hp : Formalism.L2.SG.HidaSetting.IsQuotMeasS X.B.I μR (Measure.pi ν))
    (hinv : ∀ s ∈ S, ∀ x, ooF X u u' γ (s * x) = ooF X u u' γ x) (y : ∀ v, X.Vloc u' v) :
    (haveI := FiniteDimensional.complete ℂ (X.Vpi u);
      Formalism.L2.SG.TermOp.OO νq Set.univ (X.Wu u) (X.Wu u') γ) (X.tensU u' y) =
    X.tensU u (fun v => (haveI := FiniteDimensional.complete ℂ (X.Vloc u v);
      Jv (ν v) (X.Wloc u v) (X.Wloc u' v) (γ v)) (y v)) := by
  have := FiniteDimensional.complete ℂ (X.Vpi u)
  have : ∀ v, CompleteSpace (X.Vloc u v) := fun v => FiniteDimensional.complete ℂ _
  have hWc : ∀ u₀, Continuous (X.Wu u₀) := fun u₀ => (X.Wu_spec u₀).2.2.1
  have hcont : Continuous (ooF X u u' γ) := by
    unfold ooF
    refine continuous_clm_apply.2 fun ξ => ?_
    simp only [TermOp.rankOneInnerOperator_apply]
    exact (((hWc u').comp (continuous_const.mul continuous_id)).inner continuous_const).smul (hWc u)
  have hOO : Formalism.L2.SG.TermOp.OO νq Set.univ (X.Wu u) (X.Wu u') γ =
      Formalism.L2.SG.TermOp.OO (Measure.pi ν) Set.univ (X.Wu u) (X.Wu u') γ := by
    unfold Formalism.L2.SG.TermOp.OO
    rw [Measure.restrict_univ, Measure.restrict_univ]
    exact integral_eq_of_quot μR νq (Measure.pi ν) S hS0 b hbm hb1 hq hp (ooF X u u' γ) hcont hinv
  rw [hOO]
  have hJ : ∀ v, Jv (ν v) (X.Wloc u v) (X.Wloc u' v) (γ v) =
      ∫ t, TermOp.rk1 (X.Wloc u v t) (X.Wloc u' v ((γ v)⁻¹ * t)) ∂(ν v) := by
    intro v
    simp only [Jv, Formalism.L2.SG.TermOp.OO, Measure.restrict_univ]
  simp only [hJ, Formalism.L2.SG.TermOp.OO, Measure.restrict_univ]
  have hLc : ∀ v, Continuous fun t : Formalism.REAL.UJ (X.B.I.ε v) =>
      TermOp.rk1 (X.Wloc u v t) (X.Wloc u' v ((γ v)⁻¹ * t)) := by
    intro v
    refine continuous_clm_apply.2 fun ξ => ?_
    simp only [TermOp.rankOneInnerOperator_apply]
    exact (((X.Wloc_cont u' v).comp (continuous_const.mul continuous_id)).inner
      continuous_const).smul (X.Wloc_cont u v)
  have hnormf : ∀ x : X.B.I.Ginf, ‖TermOp.rk1 (X.Wu u x) (X.Wu u' (γ⁻¹ * x))‖ =
      ∏ v, ‖TermOp.rk1 (X.Wloc u v (x v)) (X.Wloc u' v ((γ v)⁻¹ * x v))‖ := by
    intro x
    simp only [norm_rk1_eq_mul_norm, X.Wu_tens, norm_tensU_eq_prod_norm, Pi.mul_apply, Pi.inv_apply,
      Finset.prod_mul_distrib]
  have hmeasf : AEStronglyMeasurable (fun x : X.B.I.Ginf => TermOp.rk1 (X.Wu u x) (X.Wu u' (γ⁻¹ * x)))
      (Measure.pi ν) := hcont.aestronglyMeasurable
  apply eq_of_inner_tensU_eq X u
  intro z
  by_cases hint : ∀ v, Integrable (fun t : Formalism.REAL.UJ (X.B.I.ε v) =>
      TermOp.rk1 (X.Wloc u v t) (X.Wloc u' v ((γ v)⁻¹ * t))) (ν v)
  · have hfint : Integrable (fun x : X.B.I.Ginf => TermOp.rk1 (X.Wu u x) (X.Wu u' (γ⁻¹ * x)))
        (Measure.pi ν) :=
      Integrable.mono' (Integrable.fintype_prod_dep fun v => (hint v).norm) hmeasf
        (Filter.Eventually.of_forall fun x => (hnormf x).le)
    have hpt : ∀ x : X.B.I.Ginf,
        inner ℂ (X.tensU u z) (TermOp.rk1 (X.Wu u x) (X.Wu u' (γ⁻¹ * x)) (X.tensU u' y)) =
          ∏ v, inner ℂ (z v) (TermOp.rk1 (X.Wloc u v (x v)) (X.Wloc u' v ((γ v)⁻¹ * x v)) (y v)) := by
      intro x
      simp only [TermOp.rankOneInnerOperator_apply, X.Wu_tens, inner_smul_right, X.tensU_inner, Pi.mul_apply,
        Pi.inv_apply, Finset.prod_mul_distrib]
    rw [ContinuousLinearMap.integral_apply hfint, ← integral_inner (hfint.apply_continuousLinearMap _),
      X.tensU_inner]
    simp_rw [hpt]
    rw [integral_fintype_prod_eq_prod (fun v t =>
      inner ℂ (z v) (TermOp.rk1 (X.Wloc u v t) (X.Wloc u' v ((γ v)⁻¹ * t)) (y v)))]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [ContinuousLinearMap.integral_apply (hint v),
      ← integral_inner ((hint v).apply_continuousLinearMap _)]
  · push Not at hint
    obtain ⟨v0, hv0⟩ := hint
    have hR0 : X.tensU u (fun v => (∫ t, TermOp.rk1 (X.Wloc u v t) (X.Wloc u' v ((γ v)⁻¹ * t)) ∂(ν v))
        (y v)) = 0 := by
      apply tensU_eq_zero_of_apply_eq_zero X u _ v0
      simp only [integral_undef hv0, ContinuousLinearMap.zero_apply]
    have hL0 : (∫ x, TermOp.rk1 (X.Wu u x) (X.Wu u' (γ⁻¹ * x)) ∂(Measure.pi ν)) (X.tensU u' y) = 0 := by
      by_cases hf : Integrable (fun x : X.B.I.Ginf => TermOp.rk1 (X.Wu u x) (X.Wu u' (γ⁻¹ * x)))
          (Measure.pi ν)
      · have h0 : ∫ x, ‖TermOp.rk1 (X.Wu u x) (X.Wu u' (γ⁻¹ * x))‖ ∂(Measure.pi ν) = 0 := by
          simp_rw [hnormf]
          rw [integral_fintype_prod_eq_prod (fun v t =>
            ‖TermOp.rk1 (X.Wloc u v t) (X.Wloc u' v ((γ v)⁻¹ * t))‖)]
          exact Finset.prod_eq_zero (Finset.mem_univ v0)
            (integral_undef fun hh => hv0 ((integrable_norm_iff
              (hLc v0).aestronglyMeasurable).1 hh))
        have hae := (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg _) hf.norm).1 h0
        have hae' : (fun x : X.B.I.Ginf => TermOp.rk1 (X.Wu u x) (X.Wu u' (γ⁻¹ * x))) =ᵐ[Measure.pi ν] 0 := by
          filter_upwards [hae] with x hx
          simpa using hx
        rw [integral_congr_ae hae']
        simp
      · rw [integral_undef hf, ContinuousLinearMap.zero_apply]
    rw [hL0, hR0]
end Formalism.L2.SG.Pf.Carrier.JointQuot
