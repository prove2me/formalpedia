-- Prove2me | solution 1 for Formalism.L2.Th1.D.GaussNormEstimates.sigma_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:56:13.267749+00:00
-- url     : https://prove2.me/submissions/7b3b8cce-0829-4527-8318-f6db1f858db7

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Theorems.hex_81.hex_5b.Thm_Formalism_L2_Th1_D_GaussNormEstimates_two_not_dvd
import Theorems.hex_0b.hex_29.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normKZ_one
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_e4.hex_bd.Thm_Formalism_L2_Th1_D_KF_l_inv_lt_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.D.GaussNormEstimates
variable {l : ℕ} [hl : Fact l.Prime]
namespace Formalism.L2.Th1.D.GaussNormEstimates
theorem _root_.solution (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (hσ : UnrOK (MaximalUnramifiedExtension l) l σ) (c : ℤ)
    (hin : ¬ ∃ a : ZMod l, a ^ 2 = (c : ZMod l)) (R : MaximalUnramifiedExtension l) (hR : R ^ 2 = (c : MaximalUnramifiedExtension l)) :
    σ R = -R := by
  obtain ⟨-, h2, hnl, -, hfr⟩ := hσ
  have hc0 : (c : ZMod l) ≠ 0 := by
    intro h; exact hin ⟨0, by rw [h]; simp⟩
  have hc : ¬ (l : ℤ) ∣ c := by
    rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hR1 : ‖R‖ = 1 := by
    have h1 : ‖R‖ ^ 2 = 1 := by rw [← norm_pow, hR, normKZ_one hc]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h1
  have hs : σ R ^ 2 = R ^ 2 := by rw [← map_pow, hR, map_intCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with h | h
  · exfalso
    have hodd : l = 2 * (l / 2) + 1 := by
      rcases hl.out.eq_two_or_odd with h' | h' <;> omega
    have heul : (c : ZMod l) ^ (l / 2) = -1 := by
      rcases ZMod.pow_div_two_eq_neg_one_or_one l hc0 with h' | h'
      · exfalso
        obtain ⟨a, ha⟩ := (ZMod.euler_criterion l hc0).2 h'
        exact hin ⟨a, by rw [ha, sq]⟩
      · exact h'
    have hN : (l : ℤ) ∣ c ^ (l / 2) + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [heul]; ring
    have hN2 : ¬ (l : ℤ) ∣ 2 - (c ^ (l / 2) + 1) := by
      intro hd
      exact two_not_dvd h2 (by simpa using dvd_add hd hN)
    have hpow : R ^ l = R * ((c ^ (l / 2) : ℤ) : MaximalUnramifiedExtension l) := by
      have h0 : R ^ l = R ^ (2 * (l / 2) + 1) := congrArg (fun n => R ^ n) hodd
      rw [h0, pow_succ, pow_mul, hR]; push_cast; ring
    have he : σ R - R ^ l = R * ((2 - (c ^ (l / 2) + 1) : ℤ) : MaximalUnramifiedExtension l) := by
      rw [h, hpow]; push_cast; ring
    have h3 := hfr R hR1.le
    rw [he, norm_mul, hR1, normKZ_one hN2, one_mul] at h3
    have h4 : ((l : ℝ))⁻¹ < 1 := KF.l_inv_lt_one l
    linarith
  · exact h
end Formalism.L2.Th1.D.GaussNormEstimates
