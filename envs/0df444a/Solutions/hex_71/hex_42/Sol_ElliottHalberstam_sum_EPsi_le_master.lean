-- Prove2me | solution 1 for ElliottHalberstam.sum_EPsi_le_master
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:36:52.004037+00:00
-- url     : https://prove2.me/submissions/c192b8df-7be5-40ba-8e8a-e67a80396bf6

import Mathlib
import Definitions.hex_d7.hex_b6.Def_EH_LargeModuli
import Definitions.hex_02.hex_0f.Def_EH_Conductor
import Theorems.hex_46.hex_a9.Thm_ElliottHalberstam_sum_large_moduli_le
import Theorems.hex_97.hex_00.Thm_ElliottHalberstam_sum_EPsi_le_primitive
import Theorems.hex_81.hex_19.Thm_ElliottHalberstam_primSum_small_le

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

theorem primSum_nonneg (N d : ℕ) : 0 ≤ primSum N d :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

end ElliottHalberstam
end

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution (x : ℝ) (Q : ℕ) {Q₁ U V : ℕ} (hQ₁ : 1 ≤ Q₁) (hU : 1 ≤ U)
    (hV : 1 ≤ V) :
    ∑ q ∈ Icc 1 Q, EPsi x q ≤
      (∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) *
        (∑ d ∈ Icc 2 Q₁, (d : ℝ) * EPsi x d +
          (Nat.log 2 Q + 1 : ℕ) * moduliBlockBound Q Q₁ U V ⌊x⌋₊) +
      (Q : ℝ) ^ 2 * Real.log (⌊x⌋₊ : ℝ) := by
  refine (sum_EPsi_le_primitive x Q).trans (add_le_add ?_ le_rfl)
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ ↦ by positivity)
  have hg0 : ∀ d, 0 ≤ ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d := fun d ↦
    mul_nonneg (by positivity) (primSum_nonneg _ d)
  have hdisj : Disjoint (Icc 2 Q₁) (Ioc Q₁ Q) := by
    rw [disjoint_left]; intro d h1 h2
    simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  calc ∑ d ∈ Icc 2 Q, ((d.totient : ℝ))⁻¹ *
        ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖psiChar x χ‖
      = ∑ d ∈ Icc 2 Q, ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d := rfl
    _ ≤ ∑ d ∈ Icc 2 Q₁ ∪ Ioc Q₁ Q, ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d :=
        sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
          simp only [mem_union, mem_Icc, mem_Ioc] at hd ⊢; omega) fun d _ _ ↦ hg0 d
    _ = ∑ d ∈ Icc 2 Q₁, ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d +
          ∑ d ∈ Ioc Q₁ Q, ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d := sum_union hdisj
    _ ≤ _ := add_le_add (sum_le_sum fun d hd ↦ primSum_small_le (mem_Icc.1 hd).1 x)
        (sum_large_moduli_le hQ₁ hU hV Q ⌊x⌋₊)
