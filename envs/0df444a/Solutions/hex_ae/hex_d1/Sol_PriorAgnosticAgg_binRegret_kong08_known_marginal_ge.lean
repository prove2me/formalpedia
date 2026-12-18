-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_kong08_known_marginal_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:59:38.448788+00:00
-- url     : https://prove2.me/submissions/1dd33b46-d42d-453c-95fc-7f571d605cbe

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

lemma binRegret_kongmu_inst_eq (f : ℝ → ℝ → ℝ) :
    binRegret f (3/10) 1 (9/20) (3/25) 1 (3/25) 1 =
      1331/3125 * (f (3/10) (3/10) - 3/10) ^ 2 + 363/6250 * (f (3/10) (783/860) - 3/10) ^ 2 +
      363/6250 * (f (783/860) (3/10) - 3/10) ^ 2 + 1431/3125 * (f (783/860) (783/860) - 6283/6360) ^ 2 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]
  ring

/-- Kong et al. (2024) aggregator with `λ̂ = 0.8` and the true prior mean `μ` (known-marginal setting). -/
theorem binRegret_kong08_known_marginal_ge :
    let θ₁ : ℝ := 3/10
    let θ₂ : ℝ := 1
    let lam : ℝ := 9/20
    let μ : ℝ := (1 - lam) * θ₁ + lam * θ₂
    (388 : ℝ) / 10000 ≤ binRegret (fun x₁ x₂ =>
        (1 - μ) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ /
        ((1 - μ) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ + μ ^ (2 * (0.8:ℝ) - 1) * (1 - x₁) * (1 - x₂)))
      θ₁ θ₂ lam (3/25) 1 (3/25) 1 := by
  intro θ₁ θ₂ lam μ
  simp only [θ₁, θ₂, lam, μ]
  rw [binRegret_kongmu_inst_eq]
  have he : (2 * (0.8:ℝ) - 1) = 3/5 := by norm_num
  have hB : ((1 - 9/20) * (3/10) + 9/20 * 1 : ℝ) = 123/200 := by norm_num
  have hA2 : (1 - 123/200 : ℝ) = 77/200 := by norm_num
  simp only [he, hB, hA2]
  have a1 : (140999/250000 : ℝ) ≤ (77/200 : ℝ) ^ ((3:ℝ)/5) := rpow35_lb (by norm_num) (by norm_num) (by norm_num)
  have a2 : (77/200 : ℝ) ^ ((3:ℝ)/5) ≤ 563997/1000000 := rpow35_ub (by norm_num) (by norm_num) (by norm_num)
  have b1 : (747007/1000000 : ℝ) ≤ (123/200 : ℝ) ^ ((3:ℝ)/5) := rpow35_lb (by norm_num) (by norm_num) (by norm_num)
  have b2 : (123/200 : ℝ) ^ ((3:ℝ)/5) ≤ 11672/15625 := rpow35_ub (by norm_num) (by norm_num) (by norm_num)
  generalize (77/200 : ℝ) ^ ((3:ℝ)/5) = A at *
  generalize (123/200 : ℝ) ^ ((3:ℝ)/5) = B at *
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have h00 : A * (3/10) * (3/10) / (A * (3/10) * (3/10) + B * (1 - 3/10) * (1 - 3/10)) ≤ 121787/1000000 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h01 : 766919/1000000 ≤ A * (3/10) * (783/860) / (A * (3/10) * (783/860) + B * (1 - 3/10) * (1 - 783/860)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h10 : 766919/1000000 ≤ A * (783/860) * (3/10) / (A * (783/860) * (3/10) + B * (1 - 783/860) * (1 - 3/10)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  generalize A * (3/10) * (3/10) / (A * (3/10) * (3/10) + B * (1 - 3/10) * (1 - 3/10)) = t00 at *
  generalize A * (3/10) * (783/860) / (A * (3/10) * (783/860) + B * (1 - 3/10) * (1 - 783/860)) = t01 at *
  generalize A * (783/860) * (3/10) / (A * (783/860) * (3/10) + B * (1 - 783/860) * (1 - 3/10)) = t10 at *
  generalize A * (783/860) * (783/860) / (A * (783/860) * (783/860) + B * (1 - 783/860) * (1 - 783/860)) = t11
  nlinarith [sq_nonneg (t11 - 6283/6360),
    mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3/10 - 121787/1000000) (by linarith : 3/10 - 121787/1000000 ≤ 3/10 - t00),
    mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 766919/1000000 - 3/10) (by linarith : 766919/1000000 - 3/10 ≤ t01 - 3/10),
    mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 766919/1000000 - 3/10) (by linarith : 766919/1000000 - 3/10 ≤ t10 - 3/10)]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    let θ₁ : ℝ := 3/10
    let θ₂ : ℝ := 1
    let lam : ℝ := 9/20
    let μ : ℝ := (1 - lam) * θ₁ + lam * θ₂
    (388 : ℝ) / 10000 ≤ binRegret (fun x₁ x₂ =>
        (1 - μ) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ /
        ((1 - μ) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ + μ ^ (2 * (0.8:ℝ) - 1) * (1 - x₁) * (1 - x₂)))
      θ₁ θ₂ lam (3/25) 1 (3/25) 1 :=
  binRegret_kong08_known_marginal_ge
