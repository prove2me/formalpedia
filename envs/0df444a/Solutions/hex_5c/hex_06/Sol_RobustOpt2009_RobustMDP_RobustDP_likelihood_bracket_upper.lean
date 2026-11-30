-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.likelihood_bracket_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:20:07.109132+00:00
-- url     : https://prove2.me/submissions/9c4374e6-797b-46d2-ad3d-c29c31083066

import Mathlib

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (a b μ : ℝ) (ha : ∀ j, a ≤ v j) (hb : ∀ j, v j ≤ b)
    (hμ : b < μ) :
    ∑ j, q j * Real.log (q j / ((1 / ∑ k, q k / (μ - v k)) * q j / (μ - v j))) ≤
      Real.log ((μ - a) / (μ - b)) := by
  have hn : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hq.2; simp at this
  obtain ⟨j0⟩ := hn
  have hd : ∀ j, 0 < μ - v j := fun j => by linarith [hb j]
  set S := ∑ k, q k / (μ - v k) with hS
  have hSpos : 0 < S := Finset.sum_pos (fun k _ => div_pos (hqpos k) (hd k)) ⟨j0, Finset.mem_univ _⟩
  have hSle : S ≤ 1 / (μ - b) := by
    have : ∑ k, q k / (μ - v k) ≤ ∑ k, q k / (μ - b) := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact div_le_div_of_nonneg_left (hqpos k).le (by linarith) (by linarith [hb k])
    rw [← Finset.sum_div, hq.2] at this
    exact this
  have hterm : ∀ j, q j * Real.log (q j / ((1 / S) * q j / (μ - v j))) ≤
      q j * Real.log ((μ - a) / (μ - b)) := by
    intro j
    refine mul_le_mul_of_nonneg_left ?_ (hqpos j).le
    have heq : q j / ((1 / S) * q j / (μ - v j)) = S * (μ - v j) := by
      field_simp [(hqpos j).ne', (hd j).ne', hSpos.ne']
    rw [heq]
    refine Real.log_le_log (mul_pos hSpos (hd j)) ?_
    calc S * (μ - v j) ≤ (1 / (μ - b)) * (μ - a) :=
          mul_le_mul hSle (by linarith [ha j]) (hd j).le (by positivity)
      _ = (μ - a) / (μ - b) := by ring
  calc _ ≤ ∑ j, q j * Real.log ((μ - a) / (μ - b)) := Finset.sum_le_sum fun j _ => hterm j
    _ = _ := by rw [← Finset.sum_mul, hq.2, one_mul]
