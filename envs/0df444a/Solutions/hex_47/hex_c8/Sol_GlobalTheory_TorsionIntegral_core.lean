-- Prove2me | solution 1 for GlobalTheory.TorsionIntegral.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:11.421054+00:00
-- url     : https://prove2.me/submissions/09b140c9-8149-4ce7-ab69-1c399f329fa8

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Theorems.hex_56.hex_33.Thm_P2M_GlobalTheory_TorsionIntegral_norm_sub_le_max__e2b2ab2c4519
import Theorems.hex_a3.hex_2b.Thm_GlobalTheory_TorsionIntegral_norm_add_eq_of_lt
import Theorems.hex_89.hex_61.Thm_GlobalTheory_TorsionIntegral_norm_y_sq
import Theorems.hex_07.hex_74.Thm_GlobalTheory_TorsionIntegral_norm_sum_three_le
import Theorems.hex_e1.hex_d5.Thm_GlobalTheory_TorsionIntegral_norm_two_le
import Theorems.hex_a6.hex_6c.Thm_GlobalTheory_TorsionIntegral_norm_three_le
import Theorems.hex_4a.hex_ca.Thm_GlobalTheory_TorsionIntegral_torsion_root_norm_bound
import Theorems.hex_7e.hex_59.Thm_GlobalTheory_UltrametricLineBounds_norm_three_le
import Theorems.hex_b3.hex_ed.Thm_GlobalTheory_UltrametricLineBounds_norm_two_le
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_UltrametricLineBounds_norm_y_sq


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
theorem _root_.solution {A B x₁ x₂ x₃ y₁ y₂ y₃ l n : K} {M : ℝ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hM : 1 < M)
    (e1 : x₁ + x₂ + x₃ = l ^ 2) (e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = A - 2 * l * n)
    (e3 : x₁ * x₂ * x₃ = n ^ 2 - B) (hy₁ : y₁ = l * x₁ + n) (hy₂ : y₂ = l * x₂ + n)
    (hy₃ : y₃ = l * x₃ + n) (h1 : M ≤ ‖x₁‖) (h2 : M ≤ ‖x₂‖) :
    M ≤ ‖x₃‖ ∧ ‖x₁ / y₁ + x₂ / y₂ + x₃ / y₃‖ ≤ M⁻¹ := by
  have h3 : M ≤ ‖x₃‖ := by
    rcases le_total ‖x₂‖ ‖x₁‖ with h | h
    · exact h2.trans (torsion_root_norm_bound hA hB e1 e2 e3 h (by linarith))
    · exact h1.trans (torsion_root_norm_bound (x₁ := x₂) (x₂ := x₁) (l := l) (n := n) hA hB
        (by linear_combination e1) (by linear_combination e2) (by linear_combination e3) h
        (by linarith))
  refine ⟨h3, ?_⟩
  have q1 : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B := by
    rw [hy₁]; linear_combination (-x₁ ^ 2) * e1 + x₁ * e2 - e3
  have q2 : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B := by
    rw [hy₂]; linear_combination (-x₂ ^ 2) * e1 + x₂ * e2 - e3
  have q3 : y₃ ^ 2 = x₃ ^ 3 + A * x₃ + B := by
    rw [hy₃]; linear_combination (-x₃ ^ 2) * e1 + x₃ * e2 - e3
  have n1 := norm_y_sq hA hB (by linarith) q1
  have n2 := norm_y_sq hA hB (by linarith) q2
  have n3 := norm_y_sq hA hB (by linarith) q3
  set a := ‖x₁‖ with ha
  set b := ‖x₂‖ with hb
  set c := ‖x₃‖ with hc
  have hab : M ≤ a * b := by nlinarith
  have hac : M ≤ a * c := by nlinarith
  have hbc : M ≤ b * c := by nlinarith
  have habc : M ^ 2 ≤ a * b * c := by nlinarith
  have hM2 : 1 < M ^ 2 := by nlinarith
  have hn : ‖n‖ ^ 2 = a * b * c := by
    rw [← norm_pow, show n ^ 2 = x₁ * x₂ * x₃ + B by rw [e3]; ring, norm_add_eq_of_lt,
      norm_mul, norm_mul]
    rw [norm_mul, norm_mul]
    linarith
  have hl : ‖l‖ ≤ ‖n‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hn, ← norm_pow, ← e1]
    refine (norm_sum_three_le _ _ _).trans (max_le (max_le ?_ ?_) ?_) <;> nlinarith
  have hMn : M ≤ ‖n‖ := by
    refine (pow_le_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hn]; exact habc
  have hyy : ‖y₁ * y₂ * y₃‖ = ‖n‖ ^ 3 := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [norm_mul, norm_mul, mul_pow, mul_pow, n1, n2, n3, ← pow_mul, mul_comm 3 2, pow_mul, hn]
    ring
  have n0 : 0 < ‖n‖ := by linarith
  have hy0 : y₁ * y₂ * y₃ ≠ 0 := by
    rw [← norm_pos_iff, hyy]; positivity
  have y1 : y₁ ≠ 0 := fun h => hy0 (by simp [h])
  have y2 : y₂ ≠ 0 := fun h => hy0 (by simp [h])
  have y3 : y₃ ≠ 0 := fun h => hy0 (by simp [h])
  have hS : x₁ * y₂ * y₃ + y₁ * x₂ * y₃ + y₁ * y₂ * x₃ = 2 * A * l * n - 3 * B * l * l := by
    rw [hy₁, hy₂, hy₃]
    linear_combination n ^ 2 * e1 + 2 * l * n * e2 + 3 * l ^ 2 * e3
  have hq : x₁ / y₁ + x₂ / y₂ + x₃ / y₃ = (2 * A * l * n - 3 * B * l * l) / (y₁ * y₂ * y₃) := by
    rw [← hS]; field_simp
  have hN : ‖2 * A * l * n - 3 * B * l * l‖ ≤ ‖n‖ ^ 2 := by
    refine (norm_sub_le_max' _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_mul, norm_mul]
      calc _ ≤ 1 * 1 * ‖n‖ * ‖n‖ := by gcongr; exact norm_two_le
        _ = _ := by ring
    · rw [norm_mul, norm_mul, norm_mul]
      calc _ ≤ 1 * 1 * ‖n‖ * ‖n‖ := by gcongr; exact norm_three_le
        _ = _ := by ring
  rw [hq, norm_div, hyy]
  calc _ ≤ ‖n‖ ^ 2 / ‖n‖ ^ 3 := by gcongr
    _ = ‖n‖⁻¹ := by field_simp
    _ ≤ M⁻¹ := by gcongr
end GlobalTheory.TorsionIntegral
