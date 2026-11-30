-- Prove2me | solution 1 for KleeWalkup67.FiveStep.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Igor Valuev
-- created : 2026-11-27T09:24:58.693079+00:00
-- url     : https://prove2.me/submissions/176e6d63-553c-4da3-b4d1-1fd4934bf5ab

import Theorems.hex_4a.hex_d0.Thm_LefebvreVariations_klee_walkup_five_ten_diameter_le_five
import Theorems.hex_44.hex_35.Thm_KleeWalkup67_FiveStep_cube_antipodes

open KleeWalkup67.FiveStep

theorem solution :
    (∀ (a : Fin 10 → EuclideanSpace ℝ (Fin 5)) (b : Fin 10 → ℝ),
        IsFacetPresentation a b → Bornology.IsBounded (Hirsch.Hpoly a b) →
        Hirsch.DiamLE (Hirsch.Hpoly a b) 5) ∧
    (∃ (a : Fin 10 → EuclideanSpace ℝ (Fin 5)) (b : Fin 10 → ℝ),
        IsFacetPresentation a b ∧ Bornology.IsBounded (Hirsch.Hpoly a b) ∧
        ∃ x ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b),
          ∃ y ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b),
            ¬ Hirsch.Reach (Hirsch.Hpoly a b) 4 x y) := by
  refine ⟨LefebvreVariations.klee_walkup_five_ten_diameter_le_five, ?_⟩
  obtain ⟨a, b, _, hfacets, hbounded, hu, hv, hlength⟩ := cube_antipodes 5
  exact ⟨a, b, hfacets, hbounded, _, hu, _, hv, fun h => (by decide : ¬ 5 ≤ 4) (hlength 4 h)⟩
