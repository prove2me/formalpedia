-- Prove2me | solution 1 for GlobalTheory.MomOne.TorsionReduction.chord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:05:46.830861+00:00
-- url     : https://prove2.me/submissions/01764bd6-53a0-48ad-bd90-22249fe1d799

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Theorems.hex_fd.hex_c6.Thm_GlobalTheory_MomOne_TorsionReduction_norm_mul_le_of_mem
import Theorems.hex_f5.hex_fd.Thm_GlobalTheory_MomOne_TorsionReduction_quad_le
import Theorems.hex_e2.hex_03.Thm_GlobalTheory_MomOne_TorsionReduction_quad_eq
import Theorems.hex_1f.hex_4a.Thm_P2M_GlobalTheory_MomOne_TorsionReduction_norm_y_sq__0bd1a5db6797
import Theorems.hex_d8.hex_ed.Thm_GlobalTheory_MomOne_TorsionReduction_third_big
import Theorems.hex_01.hex_ae.Thm_GlobalTheory_MomOne_TorsionReduction_mul_pow_two_le_triple_prod_of_ge
import Theorems.hex_a3.hex_2b.Thm_GlobalTheory_TorsionIntegral_norm_add_eq_of_lt
import Theorems.hex_07.hex_74.Thm_GlobalTheory_TorsionIntegral_norm_sum_three_le
import Theorems.hex_a6.hex_6c.Thm_GlobalTheory_TorsionIntegral_norm_three_le
import Theorems.hex_e1.hex_d5.Thm_GlobalTheory_TorsionIntegral_norm_two_le
import Theorems.hex_7e.hex_59.Thm_GlobalTheory_UltrametricLineBounds_norm_three_le
import Theorems.hex_b3.hex_ed.Thm_GlobalTheory_UltrametricLineBounds_norm_two_le
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk



set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TorsionReduction
open IsUltrametricDist WeierstrassCurve GlobalTheory.TorsionIntegral
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.MomOne.TorsionReduction
theorem _root_.solution {a₁ a₂ a₃ a₄ a₆ x₁ x₂ x₃ y₁ y₂ y₃ l n : K} {M : ℝ} (h₁ : ‖a₁‖ ≤ 1) (h₂ : ‖a₂‖ ≤ 1)
    (h₃ : ‖a₃‖ ≤ 1) (h₄ : ‖a₄‖ ≤ 1) (h₆ : ‖a₆‖ ≤ 1) (hM : 1 < M)
    (e1 : x₁ + x₂ + x₃ = l ^ 2 + a₁ * l - a₂)
    (e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = a₄ - 2 * l * n - a₁ * n - a₃ * l)
    (e3 : x₁ * x₂ * x₃ = n ^ 2 + a₃ * n - a₆) (hy₁ : y₁ = l * x₁ + n) (hy₂ : y₂ = l * x₂ + n)
    (hy₃ : y₃ = l * x₃ + n) (h1 : M ≤ ‖x₁‖) (h2 : M ≤ ‖x₂‖) :
    M ≤ ‖x₃‖ ∧ ‖x₁ / y₁ + x₂ / y₂ + x₃ / y₃‖ ≤ M⁻¹ := by
  have h3 : M ≤ ‖x₃‖ := by
    rcases le_total ‖x₂‖ ‖x₁‖ with h | h
    · exact h2.trans (third_big h₁ h₂ h₃ h₄ h₆ e1 e2 e3 h (by linarith))
    · exact h1.trans (third_big (x₁ := x₂) (x₂ := x₁) (l := l) (n := n) h₁ h₂ h₃ h₄ h₆
        (by linear_combination e1) (by linear_combination e2) (by linear_combination e3) h
        (by linarith))
  refine ⟨h3, ?_⟩
  have q1 : y₁ ^ 2 + a₁ * x₁ * y₁ + a₃ * y₁ = x₁ ^ 3 + a₂ * x₁ ^ 2 + a₄ * x₁ + a₆ := by
    rw [hy₁]; linear_combination (-x₁ ^ 2) * e1 + x₁ * e2 - e3
  have q2 : y₂ ^ 2 + a₁ * x₂ * y₂ + a₃ * y₂ = x₂ ^ 3 + a₂ * x₂ ^ 2 + a₄ * x₂ + a₆ := by
    rw [hy₂]; linear_combination (-x₂ ^ 2) * e1 + x₂ * e2 - e3
  have q3 : y₃ ^ 2 + a₁ * x₃ * y₃ + a₃ * y₃ = x₃ ^ 3 + a₂ * x₃ ^ 2 + a₄ * x₃ + a₆ := by
    rw [hy₃]; linear_combination (-x₃ ^ 2) * e1 + x₃ * e2 - e3
  have n1 := norm_y_sq' h₁ h₂ h₃ h₄ h₆ (by linarith) q1
  have n2 := norm_y_sq' h₁ h₂ h₃ h₄ h₆ (by linarith) q2
  have n3 := norm_y_sq' h₁ h₂ h₃ h₄ h₆ (by linarith) q3
  set a := ‖x₁‖ with ha
  set b := ‖x₂‖ with hb
  set c := ‖x₃‖ with hc
  have M0 : 0 < M := by linarith
  have p1 := mul_pow_two_le_triple_prod_of_ge hM h1 h2 h3
  have p2 : b * M ^ 2 ≤ a * b * c := by have := mul_pow_two_le_triple_prod_of_ge hM h2 h1 h3; linarith
  have p3 : c * M ^ 2 ≤ a * b * c := by have := mul_pow_two_le_triple_prod_of_ge hM h3 h1 h2; linarith
  have hM2 : 1 < M ^ 2 := by nlinarith
  have habc : M ^ 2 ≤ a * b * c := by nlinarith
  have hr : ‖x₁ * x₂ * x₃ + a₆‖ = a * b * c := by
    rw [norm_add_eq_of_lt, norm_mul, norm_mul]
    rw [norm_mul, norm_mul]
    linarith
  have hn : ‖n‖ ^ 2 = a * b * c := by
    rw [← hr]
    refine quad_eq (b := a₃) (by linear_combination -e3) ?_
    rw [hr]
    exact (pow_le_one₀ (norm_nonneg _) h₃).trans_lt (by linarith)
  have hl : ‖l‖ * M ≤ ‖n‖ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hn, mul_pow, ← le_div_iff₀ (by positivity)]
    have u1 : a ≤ a * b * c / M ^ 2 := by rwa [le_div_iff₀ (by positivity)]
    have u2 : b ≤ a * b * c / M ^ 2 := by rwa [le_div_iff₀ (by positivity)]
    have u3 : c ≤ a * b * c / M ^ 2 := by rwa [le_div_iff₀ (by positivity)]
    refine quad_le (b := a₁) (r := x₁ + x₂ + x₃ + a₂) (by linear_combination -e1)
      ((pow_le_one₀ (norm_nonneg _) h₁).trans (by linarith)) ?_
    refine (norm_add_le_max _ _).trans (max_le ?_ (by linarith))
    exact (norm_sum_three_le _ _ _).trans (max_le (max_le u1 u2) u3)
  have hMn : M ≤ ‖n‖ := by
    refine (pow_le_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hn]; exact habc
  have hyy : ‖y₁ * y₂ * y₃‖ = ‖n‖ ^ 3 := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [norm_mul, norm_mul, mul_pow, mul_pow, n1, n2, n3, ← pow_mul, mul_comm 3 2, pow_mul, hn]
    ring
  have n0 : 0 < ‖n‖ := by linarith
  have n0' : n ≠ 0 := norm_pos_iff.1 n0
  have hy0 : y₁ * y₂ * y₃ ≠ 0 := by
    rw [← norm_pos_iff, hyy]; positivity
  have y1 : y₁ ≠ 0 := fun h => hy0 (by simp [h])
  have y2 : y₂ ≠ 0 := fun h => hy0 (by simp [h])
  have y3 : y₃ ≠ 0 := fun h => hy0 (by simp [h])
  have hS : x₁ * y₂ * y₃ + y₁ * x₂ * y₃ + y₁ * y₂ * x₃ =
      a₃ * l ^ 2 * n - 3 * a₆ * l ^ 2 + 2 * a₄ * l * n - a₁ * l * n ^ 2 - a₂ * n ^ 2 := by
    rw [hy₁, hy₂, hy₃]
    linear_combination n ^ 2 * e1 + 2 * l * n * e2 + 3 * l ^ 2 * e3
  have k1 : ‖l / n‖ ≤ M⁻¹ := by
    rw [norm_div, inv_eq_one_div, div_le_div_iff₀ n0 M0]; linarith
  have k2 : ‖n⁻¹‖ ≤ M⁻¹ := by rw [norm_inv]; gcongr
  have Mi : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM.le
  have m1 : l / n ∈ intRing K := k1.trans Mi
  have m₁ : a₁ ∈ intRing K := h₁
  have m₂ : a₂ ∈ intRing K := h₂
  have m₃ : a₃ ∈ intRing K := h₃
  have m₄ : a₄ ∈ intRing K := h₄
  have m₆ : a₆ ∈ intRing K := h₆
  have hq : x₁ / y₁ + x₂ / y₂ + x₃ / y₃ = n ^ 3 / (y₁ * y₂ * y₃) *
      (l / n * (a₃ * (l / n) - a₁) + n⁻¹ * (2 * a₄ * (l / n) - 3 * a₆ * (l / n) ^ 2 - a₂)) := by
    have : n ^ 3 * (l / n * (a₃ * (l / n) - a₁) +
        n⁻¹ * (2 * a₄ * (l / n) - 3 * a₆ * (l / n) ^ 2 - a₂)) =
        x₁ * y₂ * y₃ + y₁ * x₂ * y₃ + y₁ * y₂ * x₃ := by
      rw [hS]; field_simp; ring
    rw [div_mul_eq_mul_div, this]; field_simp
  rw [hq, norm_mul, norm_div, hyy, norm_pow, div_self (by positivity), one_mul]
  refine (norm_add_le_max _ _).trans (max_le ((norm_mul_le_of_mem ?_).trans k1)
    ((norm_mul_le_of_mem ?_).trans k2))
  · exact sub_mem (mul_mem m₃ m1) m₁
  · exact sub_mem (sub_mem (mul_mem (mul_mem norm_two_le m₄) m1)
      (mul_mem (mul_mem norm_three_le m₆) (pow_mem m1 _))) m₂
end GlobalTheory.MomOne.TorsionReduction
