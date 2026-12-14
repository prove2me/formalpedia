-- Prove2me | solution 1 for Chemla2026.frontier_gap
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-14T17:48:03.922404+00:00
-- url     : https://prove2.me/submissions/62d0fda2-d098-49df-b43e-b2e3d4a3318f

import Theorems.hex_78.hex_88.Thm_Chemla2026_cont_attainment
import Theorems.hex_cc.hex_f1.Thm_Chemla2026_grid_frontier_bounds

open Chemla2026

theorem solution (J : ℕ) (hJ : 2 ≤ J) (η : ℝ) (hη : 0 < η) :
    |gridFrontier J η 0 - contFrontier (J * η) 0| = 2 * η ∧
    sSup ((fun ε => |gridFrontier J η ε - contFrontier (J * η) ε|) '' Set.Ici 0) = 2 * η := by
  have hp : (0 : ℝ) < J * η := by
    have : 0 < J := by omega
    positivity
  let gap (ε : ℝ) := |gridFrontier J η ε - contFrontier (J * η) ε|
  have bound (ε : ℝ) (hε : 0 ≤ ε) : gap ε ≤ 2 * η := by
    obtain ⟨hl, hu, _⟩ := grid_frontier_bounds J hJ η hη ε hε
    unfold gap
    rw [(cont_attainment _ hp ε hε).1, abs_le]
    constructor
    · linarith [(le_max_right _ _).trans hl]
    · linarith [hu.trans (min_le_right _ _)]
  have sharp : gap 0 = 2 * η := by
    have hc : contFrontier (J * η) 0 = 0 := by
      rw [(cont_attainment _ hp 0 le_rfl).1]
      rw [hM, mul_zero, Real.sqrt_zero, sub_zero, max_eq_left (Real.sqrt_nonneg _),
        Real.sq_sqrt hp.le, sub_self]
    refine le_antisymm (bound 0 le_rfl) ?_
    unfold gap
    rw [hc, sub_zero]
    exact ((le_max_left _ _).trans (grid_frontier_bounds J hJ η hη 0 le_rfl).1).trans
      (le_abs_self _)
  have he : IsGreatest (gap '' Set.Ici 0) (2 * η) := by
    refine ⟨⟨0, Set.mem_Ici.mpr le_rfl, sharp⟩, ?_⟩
    rintro _ ⟨ε, hε, rfl⟩
    exact bound ε hε
  exact ⟨sharp, he.csSup_eq⟩
