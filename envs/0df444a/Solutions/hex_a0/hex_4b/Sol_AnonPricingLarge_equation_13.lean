-- Prove2me | solution 1 for AnonPricingLarge.equation_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:49:04.498834+00:00
-- url     : https://prove2.me/submissions/6eaad6c1-63fc-4c43-b7ab-4cb2eff74dff

import Theorems.hex_61.hex_90.Thm_AnonPricingLarge_ear_beta
import Theorems.hex_05.hex_92.Thm_AnonPricingLarge_limiting_ex_ante_bound
import Theorems.hex_01.hex_c7.Thm_AnonPricingLarge_equation_12
open AnonPricingLarge
theorem solution (k : ℕ) (hk : 1 ≤ k) :
    rho k ≤ ENNReal.ofReal (earStar k) ∧
    earStar k ≤ 2 * (k : ℝ) * betaStar k ∧
    earStar k ≤ 2 / (1 - (k : ℝ) ^ k / ((Nat.factorial k : ℝ) * Real.exp k)) ∧
    2 / (1 - (k : ℝ) ^ k / ((Nat.factorial k : ℝ) * Real.exp k)) ≤
      2 / (1 - 1 / Real.sqrt (2 * Real.pi * k)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h (d : ℝ) : 2*(k:ℝ)*((1/k)/d) = 2/d := by
    rw [← mul_div_assoc]; congr 1; field_simp
  obtain ⟨he,hle⟩ := equation_12 k hk
  have hc := ear_beta k hk
  refine ⟨limiting_ex_ante_bound k hk,hc,?_,?_⟩
  · rwa [he,h] at hc
  · simpa only [h] using mul_le_mul_of_nonneg_left hle (show (0:ℝ) ≤ 2*k by positivity)
