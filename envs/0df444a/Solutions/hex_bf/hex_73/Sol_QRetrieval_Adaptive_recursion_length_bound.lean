-- Prove2me | solution 1 for QRetrieval.Adaptive.recursion_length_bound
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-30T09:22:43.805365+00:00
-- url     : https://prove2.me/submissions/7040eb88-8558-4695-8e80-65dec63e8afb

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

theorem solution (n m₁ p : ℝ) (μ : ℕ → ℝ) (J : ℕ) (hn : 0 < n)
    (hp : Real.sqrt 2 ≤ p) (hm₁ : 2 * n * p ≤ m₁) (hμ : ∀ j ≤ J, 0 ≤ μ j)
    (hrec : ∀ j < J, μ (j + 1) ≤ 2 * n * (μ j / m₁ + 1)) :
    (∀ j < J, μ (j + 1) ≤ μ j / p + 2 * n) ∧
    ∀ j ≤ J, μ j ≤ μ 0 / p ^ j + 2 * n * ∑ i ∈ Finset.range j, (p ^ i)⁻¹ ∧
      μ 0 / p ^ j + 2 * n * ∑ i ∈ Finset.range j, (p ^ i)⁻¹ ≤
        μ 0 / p ^ j + 2 * n * (Real.sqrt 2 / (Real.sqrt 2 - 1)) := by
  have hs : 1 < Real.sqrt 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hp1 : 1 < p := hs.trans_le hp
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hm0 : 0 < m₁ := (mul_pos (mul_pos (by norm_num) hn) hp0).trans_le hm₁
  have hcoef : 2 * n / m₁ ≤ 1 / p :=
    (div_le_div_iff₀ hm0 hp0).2 (by simpa using hm₁)
  have step (j : ℕ) (hj : j < J) : μ (j + 1) ≤ μ j / p + 2 * n := by
    calc
      μ (j + 1) ≤ 2 * n * (μ j / m₁ + 1) := hrec j hj
      _ = (2 * n / m₁) * μ j + 2 * n := by ring
      _ ≤ (1 / p) * μ j + 2 * n := add_le_add_left (mul_le_mul_of_nonneg_right hcoef (hμ j hj.le)) _
      _ = μ j / p + 2 * n := by ring
  have shift (j : ℕ) : (∑ i ∈ Finset.range (j + 1), (p ^ i)⁻¹) =
      (∑ i ∈ Finset.range j, (p ^ i)⁻¹) / p + 1 := by
    rw [Finset.sum_range_succ']
    simp [pow_succ, div_eq_mul_inv, Finset.mul_sum, mul_comm]
  have geometric (j : ℕ) : (∑ i ∈ Finset.range j, (p ^ i)⁻¹) ≤ p / (p - 1) := by
    induction j with
    | zero => simpa using div_nonneg hp0.le (sub_nonneg.mpr hp1.le)
    | succ j ih =>
      rw [shift]
      calc
        _ ≤ p / (p - 1) / p + 1 := by gcongr
        _ = p / (p - 1) := by field_simp [hp0.ne', (sub_pos.mpr hp1).ne']; ring
  have compare : p / (p - 1) ≤ Real.sqrt 2 / (Real.sqrt 2 - 1) :=
    (div_le_div_iff₀ (sub_pos.mpr hp1) (sub_pos.mpr hs)).2 (by nlinarith)
  refine ⟨step, ?_⟩
  intro j hj
  constructor
  · induction j with
    | zero => simp
    | succ j ih =>
      calc
        μ (j + 1) ≤ μ j / p + 2 * n := step j (by omega)
        _ ≤ (μ 0 / p ^ j + 2 * n * ∑ i ∈ Finset.range j, (p ^ i)⁻¹) / p + 2 * n := by
          gcongr
          exact ih (by omega)
        _ = _ := by rw [shift, pow_succ]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  · have h := mul_le_mul_of_nonneg_left ((geometric j).trans compare) (show 0 ≤ 2 * n by linarith)
    linarith
