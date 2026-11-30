-- Prove2me | solution 1 for GlobalTheory.MatLog.exp_logS_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:50:30.463488+00:00
-- url     : https://prove2.me/submissions/d2a129bf-25a9-49f0-8bae-0ba058d82774

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Definitions.hex_9f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryNearIdentityEqExpLogBound
import Theorems.hex_5d.hex_1a.Thm_GlobalTheory_MatLog_lc_mul
import Theorems.hex_41.hex_3a.Thm_GlobalTheory_MatLog_exp_add_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
noncomputable section
open GlobalTheory GlobalTheory.MatLog
open NormedSpace
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
namespace GlobalTheory.MatLog
theorem _root_.solution (y : A) (hy : ‖y‖ ≤ 1 / 4) : exp (logS y) = 1 + y := by
  have hy0 := norm_nonneg y
  set s : Set ℂ := Metric.ball 0 2 with hs
  let g : ℕ → ℂ → A := fun k t => (lc k * t ^ (k + 1)) • y ^ (k + 1)
  let g' : ℕ → ℂ → A := fun k t => ((-t) ^ k) • y ^ (k + 1)
  have hg : ∀ k t, t ∈ s → HasDerivAt (g k) (g' k t) t := by
    intro k t _
    refine (((hasDerivAt_pow (k + 1) t).const_mul (lc k)).smul_const (y ^ (k + 1))).congr_deriv ?_
    simp only [g', Nat.add_sub_cancel]
    congr 1
    push_cast
    rw [← mul_assoc, lc_mul, ← neg_pow]
  have hu : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hg' : ∀ k t, t ∈ s → ‖g' k t‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro k t ht
    have ht' : ‖t‖ ≤ 2 := by
      have := Metric.mem_ball.1 ht; rw [dist_zero_right] at this; linarith
    calc ‖g' k t‖ = ‖t‖ ^ k * ‖y ^ (k + 1)‖ := by simp [g', norm_smul, norm_neg, norm_pow]
      _ ≤ 2 ^ k * (1 / 4) ^ (k + 1) := by
          gcongr
          exact (norm_pow_le' y (Nat.succ_pos k)).trans (pow_le_pow_left₀ hy0 hy _)
      _ = (1 / 2) ^ k * (1 / 4) := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
      _ ≤ (1 / 2) ^ k := by
          have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
          linarith
  have h0s : (0 : ℂ) ∈ s := Metric.mem_ball_self (by norm_num)
  have hg0 : Summable fun k => g k 0 := by
    have : (fun k => g k 0) = fun _ => 0 := by funext k; simp [g]
    rw [this]; exact summable_zero
  have hl : ∀ t ∈ s, HasDerivAt (fun z => ∑' k, g k z) (∑' k, g' k t) t := fun t ht =>
    hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball _ _).isPreconnected hg hg' h0s hg0 ht
  have hmul : ∀ t ∈ s, (∑' k, g' k t) * (1 + t • y) = y := by
    intro t ht
    have ht' : ‖t‖ < 2 := by have := Metric.mem_ball.1 ht; rwa [dist_zero_right] at this
    have hx : ‖-(t • y)‖ < 1 := by
      rw [norm_neg, norm_smul]; nlinarith
    have hsum : (∑' k, g' k t) = (∑' k : ℕ, (-(t • y)) ^ k) * y := by
      rw [← (summable_geometric_of_norm_lt_one hx).tsum_mul_right]
      congr 1; funext k
      simp only [g', ← neg_smul, smul_pow, smul_mul_assoc, pow_succ]
    rw [hsum, mul_right_comm, show (1 : A) + t • y = 1 - -(t • y) by abel, geom_series_mul_neg _ hx]
    simp
  let G : ℂ → A := fun t => exp (-(∑' k, g k t)) * (1 + t • y)
  have hG : ∀ t ∈ s, HasDerivAt G 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun z => exp (-(∑' k, g k z)))
        (exp (-(∑' k, g k t)) * (-(∑' k, g' k t))) t := by
      have := (hasFDerivAt_exp (𝕂 := ℂ) (x := -(∑' k, g k t))).comp_hasDerivAt t (hl t ht).neg
      refine this.congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun z : ℂ => (1 : A) + z • y) ((1 : ℂ) • y) t :=
      ((hasDerivAt_id t).smul_const y).const_add 1
    have h3 := (h1.mul h2).congr_deriv (show _ = (0 : A) by
      rw [one_smul, mul_assoc, neg_mul, hmul t ht]; ring)
    exact h3
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (𝕜 := ℂ) (f := G)
    (convex_ball _ _).isPreconnected (fun t ht => (hG t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hG t ht).deriv) (show (1 : ℂ) ∈ s from by rw [hs, Metric.mem_ball, dist_zero_right]; norm_num) h0s
  have e1 : (∑' k, g k 1) = logS y := by simp [g, logS]
  have e0 : (∑' k, g k 0) = 0 := by simp [g]
  simp only [G, e1, e0, neg_zero, NormedSpace.exp_zero, zero_smul, add_zero, one_mul, one_smul] at hconst
  calc exp (logS y) = exp (logS y) * (exp (-logS y) * (1 + y)) := by rw [hconst, mul_one]
    _ = 1 + y := by rw [← mul_assoc, ← exp_add_comm, add_neg_cancel, NormedSpace.exp_zero, one_mul]
end GlobalTheory.MatLog
