-- Prove2me | solution 1 for GreedyUniformity.bias_mixedSpider_tuned_le_moments
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:44:34.863427+00:00
-- url     : https://prove2.me/submissions/0dc9e27d-a4ba-4ac8-8260-61c25f1e5b83

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Theorems.hex_8f.hex_2d.Thm_GreedyUniformity_mixedSpider_first_average_le
public import Theorems.hex_ae.hex_7a.Thm_GreedyUniformity_mixedSpider_second_average_le
public import Theorems.hex_49.hex_8f.Thm_GreedyUniformity_bias_mixedSpider_tuned_eq_expectation


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k : ℕ} (hk : 0 < k) :
    bias (mixedSpider k (mixedSpiderTunedL k)) ≤
      (k : ℚ) / (2 ^ k : ℚ) ^ 3 +
        binomialAverageQ k (fun j => |mixedSpiderW k j|) /
          (2 ^ k : ℚ) ^ 2 := by
  rw [bias_mixedSpider_tuned_eq_expectation hk]
  unfold mixedSpiderTunedExpectation
  have h1 := mixedSpider_first_average_le hk
  have h2 := mixedSpider_second_average_le hk
  have h1' :
      (1 / 2 : ℚ) *
          binomialAverageQ k
            (fun j =>
              mixedSpiderW k j ^ 2 /
                (mixedSpiderA k ^ 2 *
                  (mixedSpiderA k + mixedSpiderW k j))) ≤
        (k : ℚ) / (2 ^ k : ℚ) ^ 3 := by
    calc
      (1 / 2 : ℚ) *
          binomialAverageQ k
            (fun j =>
              mixedSpiderW k j ^ 2 /
                (mixedSpiderA k ^ 2 *
                  (mixedSpiderA k + mixedSpiderW k j))) ≤
          (1 / 2 : ℚ) *
            (2 * (k : ℚ) / (2 ^ k : ℚ) ^ 3) := by
              exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (k : ℚ) / (2 ^ k : ℚ) ^ 3 := by ring
  have h2' :
      (1 / 2 : ℚ) *
          binomialAverageQ k
            (fun j =>
              |mixedSpiderW k j| /
                (mixedSpiderA k *
                  (mixedSpiderA k + mixedSpiderW k j))) ≤
        binomialAverageQ k (fun j => |mixedSpiderW k j|) /
          (2 ^ k : ℚ) ^ 2 := by
    calc
      (1 / 2 : ℚ) *
          binomialAverageQ k
            (fun j =>
              |mixedSpiderW k j| /
                (mixedSpiderA k *
                  (mixedSpiderA k + mixedSpiderW k j))) ≤
          (1 / 2 : ℚ) *
            ((2 / (2 ^ k : ℚ) ^ 2) *
              binomialAverageQ k (fun j => |mixedSpiderW k j|)) := by
                exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = binomialAverageQ k (fun j => |mixedSpiderW k j|) /
          (2 ^ k : ℚ) ^ 2 := by ring
  calc
    (1 / 2 : ℚ) *
        (binomialAverageQ k
            (fun j =>
              mixedSpiderW k j ^ 2 /
                (mixedSpiderA k ^ 2 *
                  (mixedSpiderA k + mixedSpiderW k j))) +
          binomialAverageQ k
            (fun j =>
              |mixedSpiderW k j| /
                (mixedSpiderA k *
                  (mixedSpiderA k + mixedSpiderW k j)))) =
      (1 / 2 : ℚ) *
          binomialAverageQ k
            (fun j =>
              mixedSpiderW k j ^ 2 /
                (mixedSpiderA k ^ 2 *
                  (mixedSpiderA k + mixedSpiderW k j))) +
        (1 / 2 : ℚ) *
          binomialAverageQ k
            (fun j =>
              |mixedSpiderW k j| /
                (mixedSpiderA k *
                  (mixedSpiderA k + mixedSpiderW k j))) := by ring
    _ ≤ (k : ℚ) / (2 ^ k : ℚ) ^ 3 +
        binomialAverageQ k (fun j => |mixedSpiderW k j|) /
          (2 ^ k : ℚ) ^ 2 := add_le_add h1' h2'
end GreedyUniformity
