-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_kong08_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:43:55.149622+00:00
-- url     : https://prove2.me/submissions/a2026043-c23e-46bf-87eb-99abce545538

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

lemma rpow35_lb {y a : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (h : a ^ 5 ≤ y ^ 3) : a ≤ y ^ ((3:ℝ)/5) := by
  have h1 : a = (a ^ 5) ^ ((1:ℝ)/5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have h2 : y ^ ((3:ℝ)/5) = (y ^ 3) ^ ((1:ℝ)/5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  rw [h1, h2]; exact Real.rpow_le_rpow (by positivity) h (by norm_num)

lemma rpow35_ub {y a : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (h : y ^ 3 ≤ a ^ 5) : y ^ ((3:ℝ)/5) ≤ a := by
  have h1 : a = (a ^ 5) ^ ((1:ℝ)/5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have h2 : y ^ ((3:ℝ)/5) = (y ^ 3) ^ ((1:ℝ)/5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  rw [h1, h2]; exact Real.rpow_le_rpow (by positivity) h (by norm_num)

lemma binRegret_kong_inst_eq (f : ℝ → ℝ → ℝ) :
    binRegret f (1/4) 1 (5/8) (1/4) 1 (1/4) 1 =
      27/128 * (f (1/4) (1/4) - 1/4) ^ 2 + 9/128 * (f (1/4) (83/92) - 1/4) ^ 2 +
      9/128 * (f (83/92) (1/4) - 1/4) ^ 2 + 83/128 * (f (83/92) (83/92) - 323/332) ^ 2 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]
  ring

/-- Kong et al. (2024) aggregator with `λ̂ = 0.8` and prior proxy `μ̂ = (x₁+x₂)/2`. -/
theorem binRegret_kong08_ge :
    (32 : ℝ) / 1000 ≤ binRegret (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * (1 - x₁) * (1 - x₂)))
      (1/4) 1 (5/8) (1/4) 1 (1/4) 1 := by
  rw [binRegret_kong_inst_eq]
  have he : (2 * (0.8:ℝ) - 1) = 3/5 := by norm_num
  simp only [he]
  norm_num
  -- bounds on the four rpow values
  have a1 : (420733/500000 : ℝ) ≤ (3/4 : ℝ) ^ ((3:ℝ)/5) := rpow35_lb (by norm_num) (by norm_num) (by norm_num)
  have a2 : (3/4 : ℝ) ^ ((3:ℝ)/5) ≤ 841467/1000000 := rpow35_ub (by norm_num) (by norm_num) (by norm_num)
  have b1 : (17411/40000 : ℝ) ≤ (1/4 : ℝ) ^ ((3:ℝ)/5) := rpow35_lb (by norm_num) (by norm_num) (by norm_num)
  have b2 : (1/4 : ℝ) ^ ((3:ℝ)/5) ≤ 108819/250000 := rpow35_ub (by norm_num) (by norm_num) (by norm_num)
  have c1 : (298769/500000 : ℝ) ≤ (39/92 : ℝ) ^ ((3:ℝ)/5) := rpow35_lb (by norm_num) (by norm_num) (by norm_num)
  have c2 : (39/92 : ℝ) ^ ((3:ℝ)/5) ≤ 597539/1000000 := rpow35_ub (by norm_num) (by norm_num) (by norm_num)
  have d1 : (359139/500000 : ℝ) ≤ (53/92 : ℝ) ^ ((3:ℝ)/5) := rpow35_lb (by norm_num) (by norm_num) (by norm_num)
  have d2 : (53/92 : ℝ) ^ ((3:ℝ)/5) ≤ 718279/1000000 := rpow35_ub (by norm_num) (by norm_num) (by norm_num)
  generalize (3/4 : ℝ) ^ ((3:ℝ)/5) = A at *
  generalize (1/4 : ℝ) ^ ((3:ℝ)/5) = B at *
  generalize (39/92 : ℝ) ^ ((3:ℝ)/5) = C at *
  generalize (53/92 : ℝ) ^ ((3:ℝ)/5) = D at *
  have h00 : A * (1/4) * (1/4) / (A * (1/4) * (1/4) + B * (3/4) * (3/4)) ≤ 17682/100000 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h01 : 71888/100000 ≤ C * (1/4) * (83/92) / (C * (1/4) * (83/92) + D * (3/4) * (9/92)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h10 : 71888/100000 ≤ C * (83/92) * (1/4) / (C * (83/92) * (1/4) + D * (9/92) * (3/4)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  generalize A * (1/4) * (1/4) / (A * (1/4) * (1/4) + B * (3/4) * (3/4)) = t00 at *
  generalize C * (1/4) * (83/92) / (C * (1/4) * (83/92) + D * (3/4) * (9/92)) = t01 at *
  generalize C * (83/92) * (1/4) / (C * (83/92) * (1/4) + D * (9/92) * (3/4)) = t10 at *
  nlinarith [sq_nonneg ((9 / 92 : ℝ) ^ ((3:ℝ)/5) * (83 / 92) * (83 / 92) /
              ((9 / 92 : ℝ) ^ ((3:ℝ)/5) * (83 / 92) * (83 / 92) + (83 / 92 : ℝ) ^ ((3:ℝ)/5) * (9 / 92) * (9 / 92)) -
            323 / 332), mul_le_mul_of_nonneg_left h00 (by norm_num : (0:ℝ) ≤ 1),
    mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/4 - 17682/100000) (by linarith : 1/4 - 17682/100000 ≤ 1/4 - t00),
    mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 71888/100000 - 1/4) (by linarith : 71888/100000 - 1/4 ≤ t01 - 1/4),
    mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 71888/100000 - 1/4) (by linarith : 71888/100000 - 1/4 ≤ t10 - 1/4)]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (32 : ℝ) / 1000 ≤ binRegret (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * (1 - x₁) * (1 - x₂)))
      (1/4) 1 (5/8) (1/4) 1 (1/4) 1 :=
  binRegret_kong08_ge
