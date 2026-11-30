-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.random_walk_spectral_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:37:14.304821+00:00
-- url     : https://prove2.me/submissions/ed0df92c-9e9d-4656-bb75-88fdf45e9052

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace RamanujanLiftTower136.Tower.GP2136

theorem two_sqrt_lt (p : ℕ) (hp : 2 ≤ p) : 2 * Real.sqrt p < (p : ℝ) + 1 := by
  have h0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by positivity)
  have h1 : (1 : ℝ) < Real.sqrt p := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hp)
  nlinarith [sq_nonneg (Real.sqrt p - 1)]

theorem walk_gap {V : Type} [Fintype V] {d : ℕ} (f : Fin d → V → V) (p : ℕ) (hp : 2 ≤ p)
    (hd : d = p + 1) (h : V → ℝ) (l : ℝ) (hA : ∀ t, ∑ j, h (f j t) = l * h t)
    (hl : |l| ≤ 2 * Real.sqrt p) :
    (∀ t, (∑ j, h (f j t)) / d = (l / d) * h t) ∧
    |l / d| ≤ 2 * Real.sqrt ((d : ℝ) - 1) / d ∧
    0 < 1 - 2 * Real.sqrt ((d : ℝ) - 1) / d ∧
    1 - 2 * Real.sqrt ((d : ℝ) - 1) / d ≤ 1 - |l / d| := by
  have hdpos : (0 : ℝ) < d := by rw [hd]; positivity
  have hd1 : (d : ℝ) - 1 = p := by rw [hd]; push_cast; ring
  have key : |l / d| ≤ 2 * Real.sqrt ((d : ℝ) - 1) / d := by
    rw [abs_div, abs_of_pos hdpos, hd1]
    exact div_le_div_of_nonneg_right hl hdpos.le
  refine ⟨fun t => by rw [hA t]; ring, key, ?_, by linarith⟩
  rw [hd1, sub_pos, div_lt_one hdpos]
  have := two_sqrt_lt p hp
  rw [hd]; push_cast; linarith

end RamanujanLiftTower136.Tower.GP2136

theorem solution :
    (∀ p : ℕ, 2 ≤ p → 2 * Real.sqrt p < (p : ℝ) + 1) ∧
    (∀ {V : Type} [Fintype V] {d : ℕ} (f : Fin d → V → V) (p : ℕ), 2 ≤ p → d = p + 1 →
      ∀ (h : V → ℝ) (l : ℝ), (∀ t, ∑ j, h (f j t) = l * h t) → |l| ≤ 2 * Real.sqrt p →
      (∀ t, (∑ j, h (f j t)) / d = (l / d) * h t) ∧
      |l / d| ≤ 2 * Real.sqrt ((d : ℝ) - 1) / d ∧
      0 < 1 - 2 * Real.sqrt ((d : ℝ) - 1) / d ∧
      1 - 2 * Real.sqrt ((d : ℝ) - 1) / d ≤ 1 - |l / d|) :=
  ⟨RamanujanLiftTower136.Tower.GP2136.two_sqrt_lt,
    fun f p hp hd h l hA hl => RamanujanLiftTower136.Tower.GP2136.walk_gap f p hp hd h l hA hl⟩
