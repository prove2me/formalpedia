-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.likelihood_bracket_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:24.917149+00:00
-- url     : https://prove2.me/submissions/b96df5ed-5394-40b4-a30d-fea0d2e6cc6a

import Mathlib

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (jmax j₁ : Fin n) (hmax : ∀ j, v j ≤ v jmax)
    (μ : ℝ) (hμ : v jmax < μ) :
    Real.log (q jmax) + q j₁ * Real.log ((μ - v j₁) / (μ - v jmax)) ≤
      ∑ j, q j * Real.log (q j / ((1 / ∑ k, q k / (μ - v k)) * q j / (μ - v j))) := by
  have hd : ∀ j, 0 < μ - v j := fun j => by linarith [hmax j]
  have hb : 0 < μ - v jmax := sub_pos.mpr hμ
  set S := ∑ k, q k / (μ - v k) with hS
  have hSge : q jmax / (μ - v jmax) ≤ S :=
    Finset.single_le_sum (f := fun k => q k / (μ - v k))
      (fun k _ => (div_pos (hqpos k) (hd k)).le) (Finset.mem_univ jmax)
  have hSpos : 0 < S := lt_of_lt_of_le (div_pos (hqpos jmax) hb) hSge
  have hr : ∀ j, 0 ≤ Real.log ((μ - v j) / (μ - v jmax)) := fun j =>
    Real.log_nonneg ((one_le_div hb).mpr (by linarith [hmax j]))
  have hterm : ∀ j, q j * Real.log (q jmax) + q j * Real.log ((μ - v j) / (μ - v jmax)) ≤
      q j * Real.log (q j / ((1 / S) * q j / (μ - v j))) := by
    intro j
    have heq : q j / ((1 / S) * q j / (μ - v j)) = S * (μ - v j) := by
      field_simp [(hqpos j).ne', (hd j).ne', hSpos.ne']
    rw [heq, ← mul_add, ← Real.log_mul (hqpos jmax).ne' (div_pos (hd j) hb).ne']
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos (hqpos jmax) (div_pos (hd j) hb)) ?_)
      (hqpos j).le
    calc q jmax * ((μ - v j) / (μ - v jmax)) = (q jmax / (μ - v jmax)) * (μ - v j) := by ring
      _ ≤ S * (μ - v j) := mul_le_mul_of_nonneg_right hSge (hd j).le
  calc Real.log (q jmax) + q j₁ * Real.log ((μ - v j₁) / (μ - v jmax))
      ≤ Real.log (q jmax) + ∑ j, q j * Real.log ((μ - v j) / (μ - v jmax)) := by
        gcongr
        exact Finset.single_le_sum (f := fun j => q j * Real.log ((μ - v j) / (μ - v jmax)))
          (fun j _ => mul_nonneg (hqpos j).le (hr j)) (Finset.mem_univ j₁)
    _ = ∑ j, (q j * Real.log (q jmax) + q j * Real.log ((μ - v j) / (μ - v jmax))) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hq.2, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => hterm j
