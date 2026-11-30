-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.adjoin_RN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:22:05.677257+00:00
-- url     : https://prove2.me/submissions/86a0918d-2fcf-4e48-8a06-1d6e84d25a51

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Theorems.hex_69.hex_ee.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_muN_sub_RN
import Theorems.hex_fe.hex_3f.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_iZ_mem_RN
import Theorems.hex_a4.hex_8f.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_RN_mono
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
variable (l : ℕ) [Fact l.Prime]
namespace Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
theorem _root_.solution {y : ℂ_[l]} (hy : y ∈ Algebra.adjoin ℚ_[l] (product_zeroth_first_parts.rootsPrimeTo l)) :
    ∃ N : ℕ, 0 < N ∧ Nat.Coprime l N ∧ ∃ K : ℕ, (l : ℂ_[l]) ^ K * y ∈ RN l N := by
  have hp : l.Prime := Fact.out
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨n, hn, hcop, hxn⟩ := hx
    exact ⟨n, hn, hcop.symm, 0, by rw [pow_zero, one_mul]; exact muN_sub_RN l n hxn⟩
  | algebraMap r =>
    refine ⟨1, one_pos, Nat.coprime_one_right _, ?_⟩
    have hl1 : ‖(l : ℚ_[l])‖ < 1 := by
      rw [Padic.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (‖r‖ + 1) by positivity) hl1
    have hnorm : ‖(l : ℚ_[l]) ^ K * r‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      have h0 : 0 ≤ ‖r‖ := norm_nonneg _
      calc ‖(l : ℚ_[l])‖ ^ K * ‖r‖ ≤ 1 / (‖r‖ + 1) * ‖r‖ :=
            mul_le_mul_of_nonneg_right hK.le h0
        _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
    refine ⟨K, ?_⟩
    have : (l : ℂ_[l]) ^ K * algebraMap ℚ_[l] ℂ_[l] r = iZ l (⟨(l : ℚ_[l]) ^ K * r, hnorm⟩ : ℤ_[l]) := by
      show _ = algebraMap ℚ_[l] ℂ_[l] ((l : ℚ_[l]) ^ K * r)
      rw [map_mul, map_pow, map_natCast]
    rw [this]
    exact iZ_mem_RN l 1 _
  | add x y _ _ hx hy =>
    obtain ⟨N1, hN1, hc1, K1, h1⟩ := hx
    obtain ⟨N2, hN2, hc2, K2, h2⟩ := hy
    refine ⟨N1 * N2, Nat.mul_pos hN1 hN2, Nat.Coprime.mul_right hc1 hc2, K1 + K2, ?_⟩
    have hl : (l : ℂ_[l]) ∈ RN l (N1 * N2) := natCast_mem _ _
    have e : (l : ℂ_[l]) ^ (K1 + K2) * (x + y) =
        (l : ℂ_[l]) ^ K2 * ((l : ℂ_[l]) ^ K1 * x) + (l : ℂ_[l]) ^ K1 * ((l : ℂ_[l]) ^ K2 * y) := by ring
    rw [e]
    exact add_mem (mul_mem (pow_mem hl _) (RN_mono l (dvd_mul_right N1 N2) h1))
      (mul_mem (pow_mem hl _) (RN_mono l (dvd_mul_left N2 N1) h2))
  | mul x y _ _ hx hy =>
    obtain ⟨N1, hN1, hc1, K1, h1⟩ := hx
    obtain ⟨N2, hN2, hc2, K2, h2⟩ := hy
    refine ⟨N1 * N2, Nat.mul_pos hN1 hN2, Nat.Coprime.mul_right hc1 hc2, K1 + K2, ?_⟩
    have e : (l : ℂ_[l]) ^ (K1 + K2) * (x * y) = ((l : ℂ_[l]) ^ K1 * x) * ((l : ℂ_[l]) ^ K2 * y) := by ring
    rw [e]
    exact mul_mem (RN_mono l (dvd_mul_right N1 N2) h1) (RN_mono l (dvd_mul_left N2 N1) h2)
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
