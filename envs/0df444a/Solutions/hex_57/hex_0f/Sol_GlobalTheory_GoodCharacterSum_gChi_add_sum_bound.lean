-- Prove2me | solution 1 for GlobalTheory.GoodCharacterSum.gChi_add_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:45:43.552277+00:00
-- url     : https://prove2.me/submissions/1701e078-6632-41c9-9913-c49c372d5356

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_6e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TailAndSumBound
import Definitions.hex_d8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogFactorialEqSumVonMangoldtMulDiv
import Definitions.hex_5b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogDerivSeriesOfExplicitStatement
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiChiPowerSavingBoundStatement
import Definitions.hex_18.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiChiSqrtLogBoundStatement
import Definitions.hex_49.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GChiApproximationSum
import Theorems.hex_54.hex_81.Thm_GlobalTheory_GoodCharacterSum_gChi_add_sum_eq
import Theorems.hex_09.hex_26.Thm_GlobalTheory_GoodCharacterTail_tail_and_sum_bound
import Theorems.hex_08.hex_21.Thm_GlobalTheory_T_log_deriv_series_of_explicit
import Theorems.hex_b8.hex_a0.Thm_GlobalTheory_T_psi_chi_power_saving_bound
import Theorems.hex_eb.hex_a5.Thm_GlobalTheory_T_psi_chi_sqrt_log_bound
import Theorems.hex_9f.hex_31.Thm_GlobalTheory_mertens_first_vonMangoldt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.GoodCharacterSum
namespace GlobalTheory.GoodCharacterSum
theorem _root_.solution : GlobalTheory.Mem.An.ExplZeta → GlobalTheory.Mem.An.ExplChi → GlobalTheory.Mem.An.LogDerOne → GlobalTheory.Mem.An.ZeroCount → Formalism.ZeroFreeDirichlet.ZFRDirichlet → ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x₀ C : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x → ∀ (Q : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 0 < Q → x ^ (eps / 6) ≤ Real.log Q → Real.log Q ≤ x ^ (eps / 4) → χ ≠ 1 → GlobalTheoryTheory.GoodFor Q χ → ‖GlobalTheoryTheory.gChi χ x + ∑ n ∈ Icc 1 ⌊x ^ (400 : ℝ)⌋₊, (GlobalTheoryTheory.cn x n : ℂ) * χ (n : ZMod q)‖ ≤ x ^ eps ∧ ‖GlobalTheoryTheory.logDerivativeAtOne χ‖ ≤ C * Real.log x := by
  intro hZ hC hL hN hF eps h0 h1
  obtain ⟨C₁, hC₁, H1⟩ := GlobalTheory.T.psi_chi_power_saving_bound hC hL hN hF hZ
  obtain ⟨C₂, c₂, hC₂, hc₂, H2⟩ := GlobalTheory.T.psi_chi_sqrt_log_bound hC hL hN hF hZ
  obtain ⟨CM, hCM, HM⟩ : ∃ CM : ℝ, 0 ≤ CM ∧ ∀ y : ℝ, 1 ≤ y →
      |∑ n ∈ Icc 1 ⌊y⌋₊, Λ n / (n : ℝ) - Real.log y| ≤ CM := GlobalTheory.mertens_first_vonMangoldt
  have HS := GlobalTheory.T.log_deriv_series_of_explicit hZ hC hL hN hF
  obtain ⟨x₀, C, HT⟩ := GlobalTheory.GoodCharacterTail.tail_and_sum_bound eps h0 (by linarith)
    (max C₁ C₂) c₂ CM (lt_max_of_lt_left hC₁) hc₂ hCM
  refine ⟨max x₀ (max 1 ((2 : ℝ) ^ (6 / eps))), max C 1, lt_max_of_lt_right one_pos, ?_⟩
  intro x hx Q q _ χ hQ hl hu hχ hg
  have hx0 : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx2 : (2 : ℝ) ^ (6 / eps) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have h2 : (2 : ℝ) ≤ x ^ (eps / 6) := by
    have := Real.rpow_le_rpow (by positivity) hx2 (by positivity : 0 ≤ eps / 6)
    rw [← Real.rpow_mul (by norm_num), show 6 / eps * (eps / 6) = 1 by field_simp, Real.rpow_one] at this
    exact this
  have hQ3 : 3 ≤ Q := by
    have := Real.log_le_sub_one_of_pos hQ
    linarith
  have key := HT x hx0 Q hQ hl hu (fun n => ((Λ n : ℝ) : ℂ) * χ (n : ZMod q)) (-GlobalTheoryTheory.logDerivativeAtOne χ)
    (HS q χ hχ) ?_ ?_ ?_
  · refine ⟨?_, ?_⟩
    · have hz : x ≤ x ^ (400 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) ≤ 400)
        rwa [Real.rpow_one] at this
      rw [gChi_add_sum_eq χ hχ x _ (by linarith) hz, norm_neg]
      exact key.1
    · have := key.2
      rw [norm_neg] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg hx1))
  · intro y hy
    have := (abs_le.1 (HM y hy)).2
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (by linarith : ∑ n ∈ Icc 1 ⌊y⌋₊, Λ n / (n : ℝ) ≤ _)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)
  · intro u hu2
    refine le_trans (H1 Q q χ hQ3 hχ hg u hu2) (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    have : 0 < u := by linarith
    positivity
  · intro u hu2
    have : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu2
    refine le_trans (H2 Q q χ hQ3 hχ hg u hu2) ?_
    gcongr
    exact le_max_right _ _
end GlobalTheory.GoodCharacterSum
