-- Prove2me | solution 1 for SigRoute.theorem_14_exact_sup
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-28T15:49:59.036415+00:00
-- url     : https://prove2.me/submissions/0c9889e1-c4e0-4f09-be40-f8b907bb7843

import Definitions.hex_e1.hex_2d.Def_SigRoute_IsProfile
import Definitions.hex_7d.hex_7a.Def_SigRoute_Qgamma
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Tactic.Ring

open SigRoute

theorem solution (u : Arm → ℝ) (hu : ∀ X, 0 < u X) (ε : Arm → ℝ)
    (hε : ∀ X, ε X ∈ Set.Icc (0 : ℝ) 1) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (lam : ℝ) (hlam : 0 < lam) :
    Lam u (Qgamma ε γ) lam
      = 1 + eta ε u lam Arm.B + γ * max (eta ε u lam Arm.A - eta ε u lam Arm.B) 0 := by
  let c (X : Arm) := Real.exp (lam * u X) - 1
  have hc (X : Arm) : 0 ≤ c X :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam.le (hu X).le))
  let score (q : ℝ × ℝ) := q.1 * c Arm.A + q.2 * c Arm.B
  let corner (g : ℝ) := (g * ε Arm.A, (1 - g) * ε Arm.B)
  let slope := eta ε u lam Arm.A - eta ε u lam Arm.B
  let peak := eta ε u lam Arm.B + γ * max slope 0

  have feasible (g : ℝ) (hg : g ∈ Set.Icc (0 : ℝ) γ) : corner g ∈ Qgamma ε γ := by
    have hg1 := hg.2.trans hγ.2
    refine ⟨⟨⟨mul_nonneg hg.1 (hε _).1, ?_⟩, ⟨mul_nonneg (sub_nonneg.mpr hg1) (hε _).1, ?_⟩⟩,
      g, hg, le_rfl, le_rfl⟩
    · exact (mul_le_of_le_one_left (hε _).1 hg1).trans (hε _).2
    · exact (mul_le_of_le_one_left (hε _).1 (sub_le_self 1 hg.1)).trans (hε _).2

  have corner_score (g : ℝ) : score (corner g) = eta ε u lam Arm.B + g * slope := by
    dsimp [score, corner, slope, eta, c]
    ring

  have upper : ∀ v ∈ score '' Qgamma ε γ, v ≤ peak := by
    rintro _ ⟨q, ⟨_, g, hg, hA, hB⟩, rfl⟩
    calc
      score q ≤ score (corner g) :=
        add_le_add (mul_le_mul_of_nonneg_right hA (hc _)) (mul_le_mul_of_nonneg_right hB (hc _))
      _ = eta ε u lam Arm.B + g * slope := corner_score g
      _ ≤ peak := add_le_add le_rfl
        ((mul_le_mul_of_nonneg_left (le_max_left slope 0) hg.1).trans
          (mul_le_mul_of_nonneg_right hg.2 (le_max_right slope 0)))

  have attained : peak ∈ score '' Qgamma ε γ := by
    by_cases hs : 0 ≤ slope
    · refine ⟨corner γ, feasible γ ⟨hγ.1, le_rfl⟩, ?_⟩
      simpa only [peak, max_eq_left hs] using corner_score γ
    · refine ⟨corner 0, feasible 0 ⟨le_rfl, hγ.1⟩, ?_⟩
      simpa only [peak, max_eq_right (le_of_not_ge hs), mul_zero, zero_mul, add_zero] using corner_score 0

  have greatest : IsGreatest (score '' Qgamma ε γ) peak := ⟨attained, fun _ hv => upper _ hv⟩
  change 1 + sSup (score '' Qgamma ε γ) = _
  rw [greatest.csSup_eq]
  exact (add_assoc _ _ _).symm
