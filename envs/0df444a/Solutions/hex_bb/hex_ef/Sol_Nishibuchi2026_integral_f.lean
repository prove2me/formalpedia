-- Prove2me | solution 1 for Nishibuchi2026.integral_f
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:17:45.64113+00:00
-- url     : https://prove2.me/submissions/5c088e39-4be6-4a8c-b8ad-aad840e1c2cf

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
set_option autoImplicit false

/-!
# Nishibuchi (2026), "Infinitude of non-Wall-Sun-Sun primes": proved items

arXiv:2612.24870. Proofs written independently for this formalization.
-/

set_option autoImplicit false

open Finset Polynomial intervalIntegral

namespace Nishibuchi2026

/-- The `x ↦ max 0 (min …)` parts of `f_1`, `f_2` at `θ = 2/3`. -/
noncomputable def nA1 (x : ℝ) : ℝ :=
  max 0 (min (min (min (2 * (2 / 3 : ℝ)) (2 / 3 * x)) (x - 2 * (1 - 2 / 3))) (2 * x - 2 * (2 / 3)))
noncomputable def nB1 (x : ℝ) : ℝ := max 0 (min (min (2 * (1 - 2 / 3 : ℝ)) (1 / 5 * x)) (x - 2 * (2 / 3)))
noncomputable def nA2 (x : ℝ) : ℝ :=
  max 0 (min (min (min (2 * (2 / 3 : ℝ)) (2 / 5 * x)) (x - 2 * (1 - 2 / 3))) (2 * x - 2 * (2 / 3)))
noncomputable def nB2 (x : ℝ) : ℝ := max 0 (min (min (2 * (1 - 2 / 3 : ℝ)) (1 / 3 * x)) (x - 2 * (2 / 3)))

theorem lin_integral (a b c d : ℝ) :
    ∫ x in a..b, (c * x + d) = c * (b ^ 2 - a ^ 2) / 2 + d * (b - a) := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem piece {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → f x = c * x + d) :
    ∫ x in a..b, f x = c * (b ^ 2 - a ^ 2) / 2 + d * (b - a) := by
  rw [← lin_integral]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hab] at hx
  exact h x hx.1 hx.2

theorem hfx (x : ℝ) : f1 (2 / 3) x + f2 (2 / 3) x =
    2 - 1 / 2 * nA1 x - 1 / 2 * nB1 x - 1 / 2 * nA2 x - 1 / 2 * nB2 x := by
  simp only [f1, f2, nA1, nB1, nA2, nB2]; ring

theorem f_piece0 : ∫ x in (0 : ℝ)..(2 / 3 : ℝ), (f1 (2 / 3) x + f2 (2 / 3) x) = (4 / 3 : ℝ) := by
  rw [piece (c := (0 : ℝ)) (d := (2 : ℝ)) (by norm_num)
    (fun x h1 h2 => by
      have eA1 : nA1 x = (0 : ℝ) * x + (0 : ℝ) := by
        simp only [nA1, min_def, max_def]; split_ifs <;> linarith
      have eB1 : nB1 x = (0 : ℝ) * x + (0 : ℝ) := by
        simp only [nB1, min_def, max_def]; split_ifs <;> linarith
      have eA2 : nA2 x = (0 : ℝ) * x + (0 : ℝ) := by
        simp only [nA2, min_def, max_def]; split_ifs <;> linarith
      have eB2 : nB2 x = (0 : ℝ) * x + (0 : ℝ) := by
        simp only [nB2, min_def, max_def]; split_ifs <;> linarith
      rw [hfx x, eA1, eB1, eA2, eB2]
      ring)]
  norm_num

theorem f_piece1 : ∫ x in (2 / 3 : ℝ)..(10 / 9 : ℝ), (f1 (2 / 3) x + f2 (2 / 3) x) = (64 / 81 : ℝ) := by
  rw [piece (c := (-1 : ℝ)) (d := (8 / 3 : ℝ)) (by norm_num)
    (fun x h1 h2 => by
      have eA1 : nA1 x = (1 : ℝ) * x + (-2 / 3 : ℝ) := by
        simp only [nA1, min_def, max_def]; split_ifs <;> linarith
      have eB1 : nB1 x = (0 : ℝ) * x + (0 : ℝ) := by
        simp only [nB1, min_def, max_def]; split_ifs <;> linarith
      have eA2 : nA2 x = (1 : ℝ) * x + (-2 / 3 : ℝ) := by
        simp only [nA2, min_def, max_def]; split_ifs <;> linarith
      have eB2 : nB2 x = (0 : ℝ) * x + (0 : ℝ) := by
        simp only [nB2, min_def, max_def]; split_ifs <;> linarith
      rw [hfx x, eA1, eB1, eA2, eB2]
      ring)]
  norm_num

theorem f_piece2 : ∫ x in (10 / 9 : ℝ)..(4 / 3 : ℝ), (f1 (2 / 3) x + f2 (2 / 3) x) = (133 / 405 : ℝ) := by
  rw [piece (c := (-7 / 10 : ℝ)) (d := (7 / 3 : ℝ)) (by norm_num)
    (fun x h1 h2 => by
      have eA1 : nA1 x = (1 : ℝ) * x + (-2 / 3 : ℝ) := by
        simp only [nA1, min_def, max_def]; split_ifs <;> linarith
      have eB1 : nB1 x = (0 : ℝ) * x + (0 : ℝ) := by
        simp only [nB1, min_def, max_def]; split_ifs <;> linarith
      have eA2 : nA2 x = (2 / 5 : ℝ) * x + (0 : ℝ) := by
        simp only [nA2, min_def, max_def]; split_ifs <;> linarith
      have eB2 : nB2 x = (0 : ℝ) * x + (0 : ℝ) := by
        simp only [nB2, min_def, max_def]; split_ifs <;> linarith
      rw [hfx x, eA1, eB1, eA2, eB2]
      ring)]
  norm_num

theorem f_piece3 : ∫ x in (4 / 3 : ℝ)..(5 / 3 : ℝ), (f1 (2 / 3) x + f2 (2 / 3) x) = (67 / 180 : ℝ) := by
  rw [piece (c := (-17 / 10 : ℝ)) (d := (11 / 3 : ℝ)) (by norm_num)
    (fun x h1 h2 => by
      have eA1 : nA1 x = (1 : ℝ) * x + (-2 / 3 : ℝ) := by
        simp only [nA1, min_def, max_def]; split_ifs <;> linarith
      have eB1 : nB1 x = (1 : ℝ) * x + (-4 / 3 : ℝ) := by
        simp only [nB1, min_def, max_def]; split_ifs <;> linarith
      have eA2 : nA2 x = (2 / 5 : ℝ) * x + (0 : ℝ) := by
        simp only [nA2, min_def, max_def]; split_ifs <;> linarith
      have eB2 : nB2 x = (1 : ℝ) * x + (-4 / 3 : ℝ) := by
        simp only [nB2, min_def, max_def]; split_ifs <;> linarith
      rw [hfx x, eA1, eB1, eA2, eB2]
      ring)]
  norm_num

theorem f_piece4 : ∫ x in (5 / 3 : ℝ)..(2 : ℝ), (f1 (2 / 3) x + f2 (2 / 3) x) = (37 / 180 : ℝ) := by
  rw [piece (c := (-13 / 10 : ℝ)) (d := (3 : ℝ)) (by norm_num)
    (fun x h1 h2 => by
      have eA1 : nA1 x = (1 : ℝ) * x + (-2 / 3 : ℝ) := by
        simp only [nA1, min_def, max_def]; split_ifs <;> linarith
      have eB1 : nB1 x = (1 / 5 : ℝ) * x + (0 : ℝ) := by
        simp only [nB1, min_def, max_def]; split_ifs <;> linarith
      have eA2 : nA2 x = (2 / 5 : ℝ) * x + (0 : ℝ) := by
        simp only [nA2, min_def, max_def]; split_ifs <;> linarith
      have eB2 : nB2 x = (1 : ℝ) * x + (-4 / 3 : ℝ) := by
        simp only [nB2, min_def, max_def]; split_ifs <;> linarith
      rw [hfx x, eA1, eB1, eA2, eB2]
      ring)]
  norm_num

theorem f_piece5 : ∫ x in (2 : ℝ)..(10 / 3 : ℝ), (f1 (2 / 3) x + f2 (2 / 3) x) = (4 / 15 : ℝ) := by
  rw [piece (c := (-3 / 10 : ℝ)) (d := (1 : ℝ)) (by norm_num)
    (fun x h1 h2 => by
      have eA1 : nA1 x = (0 : ℝ) * x + (4 / 3 : ℝ) := by
        simp only [nA1, min_def, max_def]; split_ifs <;> linarith
      have eB1 : nB1 x = (1 / 5 : ℝ) * x + (0 : ℝ) := by
        simp only [nB1, min_def, max_def]; split_ifs <;> linarith
      have eA2 : nA2 x = (2 / 5 : ℝ) * x + (0 : ℝ) := by
        simp only [nA2, min_def, max_def]; split_ifs <;> linarith
      have eB2 : nB2 x = (0 : ℝ) * x + (2 / 3 : ℝ) := by
        simp only [nB2, min_def, max_def]; split_ifs <;> linarith
      rw [hfx x, eA1, eB1, eA2, eB2]
      ring)]
  norm_num

theorem integral_f_arch : ∫ x in (0 : ℝ)..Mθ (2 / 3), (f1 (2 / 3) x + f2 (2 / 3) x) = 89 / 27 := by
  have hM : Mθ (2 / 3) = 10 / 3 := by norm_num [Mθ]
  rw [hM]
  have hc : Continuous (fun x : ℝ => f1 (2 / 3) x + f2 (2 / 3) x) := by unfold f1 f2; fun_prop
  rw [← integral_add_adjacent_intervals (a := (0 : ℝ)) (b := (2 / 3 : ℝ)) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [← integral_add_adjacent_intervals (a := (2 / 3 : ℝ)) (b := (10 / 9 : ℝ)) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [← integral_add_adjacent_intervals (a := (10 / 9 : ℝ)) (b := (4 / 3 : ℝ)) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [← integral_add_adjacent_intervals (a := (4 / 3 : ℝ)) (b := (5 / 3 : ℝ)) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [← integral_add_adjacent_intervals (a := (5 / 3 : ℝ)) (b := (2 : ℝ)) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [f_piece0, f_piece1, f_piece2, f_piece3, f_piece4, f_piece5]
  norm_num

end Nishibuchi2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Nishibuchi2026 in
theorem solution : ∫ x in (0 : ℝ)..Mθ (2 / 3), (f1 (2 / 3) x + f2 (2 / 3) x) = 89 / 27 := by
  apply Nishibuchi2026.integral_f_arch <;> assumption
