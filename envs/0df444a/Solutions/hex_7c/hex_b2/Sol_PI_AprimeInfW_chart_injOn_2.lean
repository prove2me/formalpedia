-- Prove2me | solution 2 for PI.AprimeInfW.chart_injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:13:04.822697+00:00
-- url     : https://prove2.me/submissions/4e60a6b1-e8da-4c46-a759-1d7a149c08a7

import Mathlib
import Definitions.hex_75.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceCh
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
import Theorems.hex_3e.hex_34.Thm_PI_AprimeInfW_exp_blk_mul_proj
import Theorems.hex_e9.hex_38.Thm_PI_AprimeInfW_exp_neg_mul_exp
import Theorems.hex_31.hex_14.Thm_P2M_PI_AprimeInfW_exp_neg_mul_exp__8d02173b66db
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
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
import Theorems.hex_40.hex_a9.Thm_PI_AprimeInfW_expU_val
import Theorems.hex_7d.hex_c3.Thm_PI_AprimeInfW_exp_mul_injOn
import Theorems.hex_50.hex_8d.Thm_PI_AprimeInfW_lie_zero_of_cols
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
open MeasureTheory Topology Filter Metric Set Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Matrix
variable {n : ℕ}
namespace PI.AprimeInfW
theorem _root_.solution {α β : Type} [Fintype α] [Fintype β] (ε : Fin n → Bool) (S : Finset (Fin n))
    (L₀ : EuclideanSpace ℝ α →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) (L₁ : EuclideanSpace ℝ β →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (h3 : ∀ z, InCompl ε S (L₀ z)) (h4 : ∀ z, frob (L₀ z) = ‖z‖ ^ 2)
    (h7 : ∀ z, InBlock ε S (L₁ z)) (h8 : ∀ z, frob (L₁ z) = ‖z‖ ^ 2) :
    ∃ r : ℝ, 0 < r ∧ Set.InjOn (fun z : EuclideanSpace ℝ α × EuclideanSpace ℝ β =>
      expU ε (L₀ z.1) * expU ε (L₁ z.2)) (ball 0 r) := by
  set P := Matrix.diagonal (fun k => if k ∈ S then (0 : ℂ) else 1) with hP
  have hz : ∀ {γ : Type} [Fintype γ] (L' : EuclideanSpace ℝ γ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ),
      (∀ z, frob (L' z) = ‖z‖ ^ 2) → ∀ x, L' x = 0 → x = 0 := by
    intro γ _ L' hn x hx
    have := hn x
    rw [hx] at this
    simp only [frob, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this.symm)
  obtain ⟨r1, hr1, hi1⟩ := exp_mul_injOn (V := Unit) (LinearMap.pi fun _ => L₀) (fun _ => P) fun x hx =>
    hz L₀ h4 x (lie_zero_of_cols ε S _ (h3 x).1 (h3 x).2 (hx ()))
  obtain ⟨r2, hr2, hi2⟩ := exp_mul_injOn (V := Unit) (LinearMap.pi fun _ => L₁) (fun _ => 1) fun x hx =>
    hz L₁ h8 x (by simpa using hx ())
  refine ⟨min r1 r2, lt_min hr1 hr2, fun z hz' z' hz'' he => ?_⟩
  have hb1 : ∀ p : EuclideanSpace ℝ α × EuclideanSpace ℝ β, p ∈ ball 0 (min r1 r2) → p.1 ∈ ball 0 r1 ∧ p.2 ∈ ball 0 r2 := by
    intro p hp
    rw [mem_ball_zero_iff, Prod.norm_def] at hp
    exact ⟨mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))),
      mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _)))⟩

  have hm : NormedSpace.exp (L₀ z.1) * NormedSpace.exp (L₁ z.2) =
      NormedSpace.exp (L₀ z'.1) * NormedSpace.exp (L₁ z'.2) := by
    have := congrArg (fun g : Formalism.REAL.UJ ε => ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) he
    simp only [Subgroup.coe_mul, Units.val_mul] at this
    rwa [expU_val _ _ (h3 z.1).1, expU_val _ _ (h7 z.2).1, expU_val _ _ (h3 z'.1).1,
      expU_val _ _ (h7 z'.2).1] at this
  have hblk : ∀ y, ∀ i j, (i ∉ S ∨ j ∉ S) → (-L₁ y) i j = 0 := fun y i j hij => by
    simp [(h7 y).2 i j hij]
  have hx : z.1 = z'.1 := by
    apply hi1 (hb1 z hz').1 (hb1 z' hz'').1
    funext u
    show NormedSpace.exp (L₀ z.1) * P = NormedSpace.exp (L₀ z'.1) * P
    have e1 : NormedSpace.exp (L₀ z.1) =
        NormedSpace.exp (L₀ z'.1) * NormedSpace.exp (L₁ z'.2) * NormedSpace.exp (-L₁ z.2) := by
      rw [← hm, Matrix.mul_assoc, exp_neg_mul_exp, Matrix.mul_one]
    rw [e1, Matrix.mul_assoc, Matrix.mul_assoc, exp_blk_mul_proj S _ (hblk z.2), exp_blk_mul_proj S _ (h7 z'.2).2]
  have hy : z.2 = z'.2 := by
    apply hi2 (hb1 z hz').2 (hb1 z' hz'').2
    funext u
    show NormedSpace.exp (L₁ z.2) * 1 = NormedSpace.exp (L₁ z'.2) * 1
    rw [hx] at hm
    have := congrArg (fun A => NormedSpace.exp (-L₀ z'.1) * A) hm
    simp only [← Matrix.mul_assoc, exp_neg_mul_exp', Matrix.one_mul] at this
    rw [this]
  exact Prod.ext hx hy
end PI.AprimeInfW
