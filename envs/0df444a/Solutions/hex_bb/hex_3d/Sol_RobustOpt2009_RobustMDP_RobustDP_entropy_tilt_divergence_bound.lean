-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.entropy_tilt_divergence_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:22:48.633483+00:00
-- url     : https://prove2.me/submissions/77b7dcdc-8893-42d3-99e8-5376ada6a632

import Mathlib

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (a b β : ℝ) (ha : ∀ j, a ≤ v j) (hb : ∀ j, v j ≤ b)
    (hβ : 0 ≤ β) :
    ∑ j, (q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k)) *
      Real.log ((q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k)) / q j) ≤ β * (b - a) := by
  have hn : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hq.2; simp at this
  obtain ⟨j0⟩ := hn
  set Z := ∑ k, q k * Real.exp (β * v k) with hZ
  have hZpos : 0 < Z :=
    Finset.sum_pos (fun j _ => mul_pos (hqpos j) (Real.exp_pos _)) ⟨j0, Finset.mem_univ _⟩
  have hZge : Real.exp (β * a) ≤ Z := by
    calc Real.exp (β * a) = ∑ k, q k * Real.exp (β * a) := by rw [← Finset.sum_mul, hq.2, one_mul]
      _ ≤ Z := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ha k) hβ)) (hqpos k).le
  have hlogZ : β * a ≤ Real.log Z := by
    rw [← Real.log_exp (β * a)]; exact Real.log_le_log (Real.exp_pos _) hZge
  have hl : ∀ j, Real.log ((q j * Real.exp (β * v j) / Z) / q j) = β * v j - Real.log Z := by
    intro j
    have : (q j * Real.exp (β * v j) / Z) / q j = Real.exp (β * v j) / Z := by
      field_simp [(hqpos j).ne']
    rw [this, Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
  have hp1 : ∑ j, q j * Real.exp (β * v j) / Z = 1 := by
    rw [← Finset.sum_div, div_self hZpos.ne']
  have hterm : ∀ j, (q j * Real.exp (β * v j) / Z) * Real.log ((q j * Real.exp (β * v j) / Z) / q j) ≤
      (q j * Real.exp (β * v j) / Z) * (β * b - β * a) := by
    intro j
    rw [hl j]
    refine mul_le_mul_of_nonneg_left ?_ (by have := hqpos j; positivity)
    have := mul_le_mul_of_nonneg_left (hb j) hβ
    linarith
  calc _ ≤ ∑ j, (q j * Real.exp (β * v j) / Z) * (β * b - β * a) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = β * (b - a) := by rw [← Finset.sum_mul, hp1]; ring
