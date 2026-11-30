-- Prove2me | solution 1 for FoundationsML.MultiClass.confidence_rated_smoothed_predictions_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:32:56.726631+00:00
-- url     : https://prove2.me/submissions/698d17b7-1e39-42ea-8be6-f71918208d9a

import Mathlib

open Finset in
theorem solution (N : ℕ) (Wp Wm : Fin N → ℝ) (hp : ∀ j, 0 ≤ Wp j) (hm : ∀ j, 0 ≤ Wm j)
    (hsum : ∑ j, (Wm j + Wp j) = 1) (ε : ℝ) (hε : 0 < ε) :
    (∀ j, |1 / 2 * Real.log ((Wp j + ε) / (Wm j + ε))| ≤ 1 / 2 * Real.log ((1 + ε) / ε)) ∧
    ∑ j, (Wp j * Real.exp (-(1 / 2 * Real.log ((Wp j + ε) / (Wm j + ε)))) +
        Wm j * Real.exp (1 / 2 * Real.log ((Wp j + ε) / (Wm j + ε)))) ≤
      2 * ∑ j, Real.sqrt (Wm j * Wp j) + Real.sqrt (2 * N * ε) := by
  have hle1 : ∀ j, Wp j ≤ 1 ∧ Wm j ≤ 1 := by
    intro j
    have h := single_le_sum (f := fun j => Wm j + Wp j) (fun j _ => add_nonneg (hm j) (hp j))
      (mem_univ j)
    simp only [hsum] at h
    exact ⟨by linarith [hm j], by linarith [hp j]⟩
  -- e^{c} = √((W+ + ε)/(W- + ε))
  have hexp : ∀ A B : ℝ, 0 < A → 0 < B →
      Real.exp (1 / 2 * Real.log (A / B)) = Real.sqrt (A / B) := by
    intro A B hA hB
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hA hB)]; ring_nf
  refine ⟨fun j => ?_, ?_⟩
  · -- |c_j| bound
    obtain ⟨h1, h2⟩ := hle1 j
    have hA : 0 < Wp j + ε := by linarith [hp j]
    have hB : 0 < Wm j + ε := by linarith [hm j]
    have hup : Real.log ((Wp j + ε) / (Wm j + ε)) ≤ Real.log ((1 + ε) / ε) := by
      apply Real.log_le_log (div_pos hA hB)
      rw [div_le_div_iff₀ hB hε]; nlinarith [hp j, hm j]
    have hlo : -Real.log ((1 + ε) / ε) ≤ Real.log ((Wp j + ε) / (Wm j + ε)) := by
      rw [← Real.log_inv, inv_div]
      apply Real.log_le_log (div_pos hε (by linarith))
      rw [div_le_div_iff₀ (by linarith) hB]; nlinarith [hp j, hm j]
    rw [abs_le]; constructor <;> linarith
  · -- per-block bound
    have hblock : ∀ j, Wp j * Real.exp (-(1 / 2 * Real.log ((Wp j + ε) / (Wm j + ε)))) +
        Wm j * Real.exp (1 / 2 * Real.log ((Wp j + ε) / (Wm j + ε))) ≤
        2 * Real.sqrt (Wm j * Wp j) + (Real.sqrt ε * Real.sqrt (Wp j) + Real.sqrt ε * Real.sqrt (Wm j)) := by
      intro j
      have hA : 0 < Wp j + ε := by linarith [hp j]
      have hB : 0 < Wm j + ε := by linarith [hm j]
      rw [Real.exp_neg, hexp _ _ hA hB, ← Real.sqrt_inv, inv_div]
      -- W+ √((W-+ε)/(W++ε)) ≤ √((W-+ε) W+)
      have k1 : Wp j * Real.sqrt ((Wm j + ε) / (Wp j + ε)) ≤ Real.sqrt ((Wm j + ε) * Wp j) := by
        rw [show Wp j = Real.sqrt (Wp j ^ 2) by rw [Real.sqrt_sq (hp j)], ← Real.sqrt_mul (sq_nonneg _)]
        apply Real.sqrt_le_sqrt
        rw [Real.sqrt_sq (hp j)]
        rw [mul_div_assoc', div_le_iff₀ hA]
        nlinarith [hp j, hm j, mul_nonneg (hp j) (add_nonneg (hm j) hε.le)]
      have k2 : Wm j * Real.sqrt ((Wp j + ε) / (Wm j + ε)) ≤ Real.sqrt ((Wp j + ε) * Wm j) := by
        rw [show Wm j = Real.sqrt (Wm j ^ 2) by rw [Real.sqrt_sq (hm j)], ← Real.sqrt_mul (sq_nonneg _)]
        apply Real.sqrt_le_sqrt
        rw [Real.sqrt_sq (hm j)]
        rw [mul_div_assoc', div_le_iff₀ hB]
        nlinarith [hp j, hm j, mul_nonneg (hm j) (add_nonneg (hp j) hε.le)]
      -- subadditivity of sqrt
      have sub : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
        intro x y hx hy
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y,
          mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
      have k3 : Real.sqrt ((Wm j + ε) * Wp j) ≤ Real.sqrt (Wm j * Wp j) + Real.sqrt ε * Real.sqrt (Wp j) := by
        rw [add_mul, ← Real.sqrt_mul hε.le]
        exact sub _ _ (mul_nonneg (hm j) (hp j)) (mul_nonneg hε.le (hp j))
      have k4 : Real.sqrt ((Wp j + ε) * Wm j) ≤ Real.sqrt (Wm j * Wp j) + Real.sqrt ε * Real.sqrt (Wm j) := by
        rw [add_mul, ← Real.sqrt_mul hε.le, mul_comm (Wp j) (Wm j)]
        exact sub _ _ (mul_nonneg (hm j) (hp j)) (mul_nonneg hε.le (hm j))
      linarith
    -- Cauchy–Schwarz: ∑ (√W+ + √W-) ≤ √(2N)
    have hcs : ∑ j, (Real.sqrt (Wp j) + Real.sqrt (Wm j)) ≤ Real.sqrt (2 * N) := by
      apply Real.le_sqrt_of_sq_le
      have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin N => (1:ℝ))
        (fun j => Real.sqrt (Wp j) + Real.sqrt (Wm j))
      simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at h
      have hg : ∀ j, (Real.sqrt (Wp j) + Real.sqrt (Wm j)) ^ 2 ≤ 2 * (Wm j + Wp j) := by
        intro j
        nlinarith [Real.sq_sqrt (hp j), Real.sq_sqrt (hm j),
          sq_nonneg (Real.sqrt (Wp j) - Real.sqrt (Wm j))]
      have hsum2 : ∑ j, (Real.sqrt (Wp j) + Real.sqrt (Wm j)) ^ 2 ≤ 2 := by
        calc ∑ j, (Real.sqrt (Wp j) + Real.sqrt (Wm j)) ^ 2 ≤ ∑ j, 2 * (Wm j + Wp j) :=
              sum_le_sum fun j _ => hg j
          _ = 2 := by rw [← mul_sum, hsum]; ring
      have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
      nlinarith
    calc ∑ j, (Wp j * Real.exp (-(1 / 2 * Real.log ((Wp j + ε) / (Wm j + ε)))) +
          Wm j * Real.exp (1 / 2 * Real.log ((Wp j + ε) / (Wm j + ε))))
        ≤ ∑ j, (2 * Real.sqrt (Wm j * Wp j) +
            (Real.sqrt ε * Real.sqrt (Wp j) + Real.sqrt ε * Real.sqrt (Wm j))) :=
          sum_le_sum fun j _ => hblock j
      _ = 2 * ∑ j, Real.sqrt (Wm j * Wp j) +
            Real.sqrt ε * ∑ j, (Real.sqrt (Wp j) + Real.sqrt (Wm j)) := by
          rw [sum_add_distrib, mul_sum, mul_sum]
          congr 1
          refine sum_congr rfl fun j _ => ?_
          ring
      _ ≤ 2 * ∑ j, Real.sqrt (Wm j * Wp j) + Real.sqrt ε * Real.sqrt (2 * N) := by
          have := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg ε)
          linarith
      _ = 2 * ∑ j, Real.sqrt (Wm j * Wp j) + Real.sqrt (2 * N * ε) := by
          rw [mul_comm (Real.sqrt ε), ← Real.sqrt_mul (by positivity)]
