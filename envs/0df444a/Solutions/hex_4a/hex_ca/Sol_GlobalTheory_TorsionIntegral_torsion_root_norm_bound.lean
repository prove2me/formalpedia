-- Prove2me | solution 1 for GlobalTheory.TorsionIntegral.torsion_root_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:42:33.878913+00:00
-- url     : https://prove2.me/submissions/62583722-feaa-4ade-ad71-66f25d1d2daf

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Theorems.hex_56.hex_33.Thm_P2M_GlobalTheory_TorsionIntegral_norm_sub_le_max__e2b2ab2c4519
import Theorems.hex_a3.hex_2b.Thm_GlobalTheory_TorsionIntegral_norm_add_eq_of_lt
import Theorems.hex_07.hex_74.Thm_GlobalTheory_TorsionIntegral_norm_sum_three_le
import Theorems.hex_e1.hex_d5.Thm_GlobalTheory_TorsionIntegral_norm_two_le
import Theorems.hex_b3.hex_ed.Thm_GlobalTheory_UltrametricLineBounds_norm_two_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionIntegral
open IsUltrametricDist WeierstrassCurve
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.TorsionIntegral
theorem _root_.solution {A B x₁ x₂ x₃ l n : K} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (e1 : x₁ + x₂ + x₃ = l ^ 2) (e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = A - 2 * l * n)
    (e3 : x₁ * x₂ * x₃ = n ^ 2 - B) (h12 : ‖x₂‖ ≤ ‖x₁‖) (h2 : 1 < ‖x₂‖) : ‖x₂‖ ≤ ‖x₃‖ := by
  by_contra hc
  push Not at hc
  set a := ‖x₁‖ with ha
  set b := ‖x₂‖ with hb
  set c := ‖x₃‖ with hc'
  have c0 : 0 ≤ c := norm_nonneg _
  have hl : ‖l‖ ^ 2 ≤ a := by
    rw [← norm_pow, ← e1]
    exact (norm_sum_three_le _ _ _).trans (max_le (max_le le_rfl h12) (by linarith))
  have hn : ‖n‖ ^ 2 ≤ max (a * b * c) 1 := by
    rw [← norm_pow, show n ^ 2 = x₁ * x₂ * x₃ + B by rw [e3]; ring]
    refine (norm_add_le_max _ _).trans (max_le_max ?_ hB)
    rw [norm_mul, norm_mul]
  have hab : a * b ≤ max 1 (‖l‖ * ‖n‖) := by
    have h1 : ‖x₁ * x₂ + x₁ * x₃ + x₂ * x₃‖ = a * b := by
      rw [add_assoc, norm_add_eq_of_lt, norm_mul]
      refine (norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul, norm_mul] <;>
        nlinarith
    rw [← h1, e2]
    refine (norm_sub_le_max' _ _).trans (max_le_max hA ?_)
    rw [norm_mul, norm_mul]
    have := norm_two_le (K := K)
    have h3 : 0 ≤ ‖l‖ * ‖n‖ := by positivity
    nlinarith
  have hab1 : 1 < a * b := by nlinarith
  have hab2 : a * b ≤ ‖l‖ * ‖n‖ := by
    rcases le_max_iff.1 hab with h | h
    · linarith
    · exact h
  have h4 : (a * b) ^ 2 ≤ a * max (a * b * c) 1 := by
    calc (a * b) ^ 2 ≤ (‖l‖ * ‖n‖) ^ 2 := by gcongr
      _ = ‖l‖ ^ 2 * ‖n‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have a0 : 0 < a := by linarith
  have h5 : max (a * b * c) 1 < a * b * b := by
    refine max_lt ?_ ?_
    · exact mul_lt_mul_of_pos_left hc (by linarith)
    · nlinarith
  have := mul_lt_mul_of_pos_left h5 a0
  nlinarith
end GlobalTheory.TorsionIntegral
