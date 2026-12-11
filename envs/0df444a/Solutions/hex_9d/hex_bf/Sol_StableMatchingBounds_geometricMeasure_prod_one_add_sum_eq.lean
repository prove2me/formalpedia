-- Prove2me | solution 1 for StableMatchingBounds.geometricMeasure_prod_one_add_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:41:26.694684+00:00
-- url     : https://prove2.me/submissions/797eff93-818b-4cfa-8d5d-d6ce171b9601

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open StableMatchingBounds

theorem solution {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) (hj : 0 < j) :
    let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
    (μ.prod μ) {g : ℕ × ℕ | 1 + g.1 + g.2 = j} =
      ENNReal.ofReal ((j : ℝ) * x ^ 2 * (1 - x) ^ (j - 1)) := by
  intro μ
  have hp : (⟨x, hx.1.le, hx.2.le⟩ : unitInterval) ≠ 0 := by
    intro h; have := congrArg Subtype.val h; simp at this; linarith [hx.1]
  have hset : {g : ℕ × ℕ | 1 + g.1 + g.2 = j} = ↑(Finset.antidiagonal (j-1)) := by
    ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_antidiagonal]; omega
  rw [hset, ← sum_measure_singleton]
  have h1 : ∀ q ∈ Finset.antidiagonal (j-1), (μ.prod μ) {q} = ENNReal.ofReal (x ^ 2 * (1 - x) ^ (j - 1)) := by
    intro q hq
    obtain ⟨a, b⟩ := q
    rw [Finset.mem_antidiagonal] at hq
    have : ({(a, b)} : Set (ℕ × ℕ)) = ({a} : Set ℕ) ×ˢ ({b} : Set ℕ) := by simp
    rw [this, Measure.prod_prod]
    simp only [μ, geometricMeasure_singleton hp]
    rw [← ENNReal.ofReal_mul (by have := hx.1; have := hx.2; positivity)]
    congr 1
    have : (1 - x) ^ (j-1) = (1 - x) ^ a * (1 - x) ^ b := by rw [← pow_add]; simp at hq; rw [hq]
    rw [this]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  rw [show (j - 1 + 1) = j by omega]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring
