-- Prove2me | solution 1 for ElliottHalberstam.block_moduli_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:34:47.35291+00:00
-- url     : https://prove2.me/submissions/8625ab95-9443-4666-a56d-8249676b3b4a

import Mathlib
import Definitions.hex_d7.hex_b6.Def_EH_LargeModuli
import Theorems.hex_4b.hex_2d.Thm_ElliottHalberstam_sum_primitive_psi_le

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

theorem primSum_nonneg (N d : ℕ) : 0 ≤ primSum N d :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

end ElliottHalberstam
end

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution {D U V : ℕ} (hD : 1 ≤ D) (hU : 1 ≤ U) (hV : 1 ≤ V) (N : ℕ) :
    ∑ d ∈ Ioc D (2 * D), ((d.totient : ℝ))⁻¹ * primSum N d ≤ moduliBlockBound D D U V N := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have h := sum_primitive_psi_le (Q := 2 * D) (by omega) hU hV N
  have h1 : ∑ d ∈ Ioc D (2 * D), ((d.totient : ℝ))⁻¹ * primSum N d ≤
      ∑ d ∈ Icc 2 (2 * D), (1 / (D : ℝ)) * ((d : ℝ) / d.totient * primSum N d) := by
    refine (sum_le_sum fun d hd ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
      (fun d hd ↦ by simp only [mem_Ioc, mem_Icc] at hd ⊢; omega) fun d _ _ ↦
        mul_nonneg (by positivity) (mul_nonneg (by positivity) (primSum_nonneg N d)))
    have hd' := mem_Ioc.1 hd
    have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have hDd : (D : ℝ) ≤ d := by exact_mod_cast hd'.1.le
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (primSum_nonneg N d)
    rw [one_div, inv_mul_eq_div, div_div, inv_eq_one_div, div_le_div_iff₀ hφ (by positivity)]
    nlinarith
  rw [← mul_sum] at h1
  have h2 : (1 / (D : ℝ)) * ∑ d ∈ Icc 2 (2 * D), (d : ℝ) / d.totient * primSum N d ≤
      (1 / (D : ℝ)) * (((2 * D : ℕ) : ℝ) ^ 2 * ∑ e ∈ Ioc 0 V, Λ e +
        ((2 * D : ℕ) : ℝ) ^ 3 * (U * (Real.log N + ∑ e ∈ Ioc 0 V, Λ e)) +
        (Nat.log 2 N + 1 : ℕ) * typeIIBlockBound (2 * D) U V N) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  refine h1.trans (h2.trans (le_of_eq ?_))
  unfold moduliBlockBound typeIIBlockBound
  push_cast
  field_simp
  ring
