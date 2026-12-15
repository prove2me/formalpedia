-- Prove2me | solution 1 for ElliottHalberstam.sum_smallConductorMass_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:24:21.099012+00:00
-- url     : https://prove2.me/submissions/5687b764-7ba0-4b03-8a8a-bfdef9f0f1d3

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor
import Theorems.hex_ad.hex_4a.Thm_ElliottHalberstam_sum_divisors_weight_le
import Theorems.hex_81.hex_19.Thm_ElliottHalberstam_primSum_small_le

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

theorem primSum_nonneg (N d : ℕ) : 0 ≤ primSum N d :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

end ElliottHalberstam
end

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution (x : ℝ) (D Q : ℕ) :
    ∑ q ∈ Icc 1 Q, smallConductorMass x D q ≤
      (∑ k ∈ Icc 1 Q, (k.totient : ℝ)⁻¹) * ∑ d ∈ Icc 2 D, (d : ℝ) * EPsi x d := by
  let P := fun d : ℕ ↦ if d ≤ D then primSum ⌊x⌋₊ d else 0
  have hP (d) : 0 ≤ P d := by
    unfold P
    split
    · exact primSum_nonneg _ _
    · exact le_rfl
  refine (sum_divisors_weight_le Q P hP).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ ↦ by positivity)
  calc
    _ = ∑ d ∈ Icc 2 Q with d ≤ D, (d.totient : ℝ)⁻¹ * primSum ⌊x⌋₊ d := by
      rw [sum_filter]
      refine sum_congr rfl fun d _ ↦ ?_
      by_cases h : d ≤ D <;> simp [P, h]
    _ ≤ ∑ d ∈ Icc 2 D, (d.totient : ℝ)⁻¹ * primSum ⌊x⌋₊ d := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ ↦
        mul_nonneg (by positivity) (primSum_nonneg _ _)
      intro d hd
      obtain ⟨h, hd⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp h).1, hd⟩
    _ ≤ _ := sum_le_sum fun _ hd ↦ primSum_small_le (mem_Icc.mp hd).1 x
