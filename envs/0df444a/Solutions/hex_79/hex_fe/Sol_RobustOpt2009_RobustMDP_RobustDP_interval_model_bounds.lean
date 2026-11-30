-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.interval_model_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:49.542735+00:00
-- url     : https://prove2.me/submissions/797f7193-2c4b-44a2-8a1f-b5fac87809e7

import Mathlib

theorem solution {n : ℕ} (lo hi v : Fin n → ℝ) (L U : ℝ)
    (hv : ∀ j, L ≤ v j ∧ v j ≤ U) (p : Fin n → ℝ)
    (hp : (∀ j, lo j ≤ p j ∧ p j ≤ hi j) ∧ ∑ j, p j = 1) :
    (∑ j, lo j * v j + (1 - ∑ j, lo j) * L ≤ ∑ j, p j * v j ∧
      ∑ j, p j * v j ≤ ∑ j, lo j * v j + (1 - ∑ j, lo j) * U) ∧
    (∑ j, hi j * v j - (∑ j, hi j - 1) * U ≤ ∑ j, p j * v j ∧
      ∑ j, p j * v j ≤ ∑ j, hi j * v j - (∑ j, hi j - 1) * L) := by
  obtain ⟨hb, hs⟩ := hp
  -- p = lo + r, r ≥ 0
  have hr : ∑ j, (p j - lo j) = 1 - ∑ j, lo j := by rw [Finset.sum_sub_distrib, hs]
  have hsl : ∑ j, (hi j - p j) = ∑ j, hi j - 1 := by rw [Finset.sum_sub_distrib, hs]
  have e1 : ∑ j, p j * v j = ∑ j, lo j * v j + ∑ j, (p j - lo j) * v j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, p j * v j = ∑ j, hi j * v j - ∑ j, (hi j - p j) * v j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have a1 : (1 - ∑ j, lo j) * L ≤ ∑ j, (p j - lo j) * v j := by
    rw [← hr, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hv j).1 (sub_nonneg.mpr (hb j).1)
  have a2 : ∑ j, (p j - lo j) * v j ≤ (1 - ∑ j, lo j) * U := by
    rw [← hr, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hv j).2 (sub_nonneg.mpr (hb j).1)
  have b1 : (∑ j, hi j - 1) * L ≤ ∑ j, (hi j - p j) * v j := by
    rw [← hsl, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hv j).1 (sub_nonneg.mpr (hb j).2)
  have b2 : ∑ j, (hi j - p j) * v j ≤ (∑ j, hi j - 1) * U := by
    rw [← hsl, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hv j).2 (sub_nonneg.mpr (hb j).2)
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
