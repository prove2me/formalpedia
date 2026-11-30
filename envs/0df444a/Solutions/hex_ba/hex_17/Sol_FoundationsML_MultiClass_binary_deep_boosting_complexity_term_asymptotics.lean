-- Prove2me | solution 1 for FoundationsML.MultiClass.binary_deep_boosting_complexity_term_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:43:21.610578+00:00
-- url     : https://prove2.me/submissions/f841f184-7f32-42a7-9f1c-1c57c4b436c9

import Mathlib
import Theorems.hex_01.hex_4d.Thm_FoundationsML_MultiClass_deep_boosting_theorem1_complexity_term_asymptotics

open FoundationsML.MultiClass

open Filter Asymptotics in
theorem solution (p : ℕ) (hp : 2 ≤ p) (ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) :
    let C : ℕ → ℝ := fun m => 2 / ρ * Real.sqrt (Real.log p / m) +
      Real.sqrt (⌈4 / ρ ^ 2 * Real.log (ρ ^ 2 * m / Real.log p)⌉₊ * Real.log p / m +
        Real.log (2 / δ) / (2 * m))
    C =O[atTop] (fun m : ℕ =>
      Real.sqrt (Real.log p / (ρ ^ 2 * m) * Real.log (ρ ^ 2 * m / Real.log p))) := by
  intro C
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hG := deep_boosting_theorem1_complexity_term_asymptotics 2 p le_rfl hp ρ δ hρ hδ
  simp only at hG
  have e1 : ∀ m : ℕ, ((2 : ℕ) : ℝ) ^ 2 * ρ ^ 2 * m / (4 * Real.log p) = ρ ^ 2 * m / Real.log p := by
    intro m; push_cast; field_simp; ring
  have e2 : ∀ m : ℕ, ρ ^ 2 * ((2 : ℕ) : ℝ) ^ 2 * m / (4 * Real.log p) = ρ ^ 2 * m / Real.log p := by
    intro m; push_cast; field_simp; ring
  simp only [e1, e2] at hG
  -- C = G + (1/ρ) √(log p / m)
  have hsplit : C = fun m : ℕ => (2 / (((2 : ℕ) : ℝ) * ρ) * Real.sqrt (Real.log p / m) +
      Real.sqrt (⌈4 / ρ ^ 2 * Real.log (ρ ^ 2 * m / Real.log p)⌉₊ * Real.log p / m +
        Real.log (2 / δ) / (2 * m))) + 1 / ρ * Real.sqrt (Real.log p / m) := by
    funext m; simp only [C]; push_cast; field_simp; ring
  rw [hsplit]
  refine hG.add ?_
  -- the extra term is O of the target
  apply IsBigO.of_bound 1
  have hev : ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log (ρ ^ 2 * m / Real.log p) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp 1 * Real.log p / ρ ^ 2)
    filter_upwards [eventually_ge_atTop N] with m hm
    have hmN : (N : ℝ) ≤ m := by exact_mod_cast hm
    rw [Real.le_log_iff_exp_le (by
      have : (0 : ℝ) < m := lt_of_lt_of_le (lt_of_le_of_lt (by positivity) hN) hmN
      positivity)]
    rw [le_div_iff₀ hlp]
    have h1 : Real.exp 1 * Real.log p < ρ ^ 2 * m := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ρ ^ 2)).1 (lt_of_lt_of_le hN hmN)
      linarith
    linarith
  filter_upwards [hev, eventually_gt_atTop 0] with m hm hm0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.sqrt_nonneg _), one_mul]
  have hA : 0 ≤ Real.log p / (ρ ^ 2 * m) := by positivity
  calc 1 / ρ * Real.sqrt (Real.log p / m) = Real.sqrt (Real.log p / (ρ ^ 2 * m)) := by
        rw [show Real.log p / (ρ ^ 2 * m) = (Real.log p / m) / ρ ^ 2 by field_simp,
          Real.sqrt_div' _ (sq_nonneg ρ), Real.sqrt_sq hρ.le]
        ring
    _ ≤ Real.sqrt (Real.log p / (ρ ^ 2 * m) * Real.log (ρ ^ 2 * m / Real.log p)) := by
        apply Real.sqrt_le_sqrt
        nlinarith
