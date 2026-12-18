-- Prove2me | solution 1 for CreativeOwnership.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:09:38.555207+00:00
-- url     : https://prove2.me/submissions/73906114-359c-4ab5-b478-dea07a0c7448

import Mathlib
import Definitions.hex_3d.hex_0e.Def_CreativeOwnership_Core_Generator

open CreativeOwnership

theorem solution {d : ℕ} (g : Generator (Creation d)) :
    (IsConvexValued g ↔ ⇑g = ⇑(gConv (Creation d)) ∘ ⇑g) ∧
      (IsConvexValued g ↔ ⇑g = ⇑g ∘ ⇑(gConv (Creation d))) := by
  have hc : ∀ C : Set (Creation d), gConv (Creation d) C = convexHull ℝ C := fun _ => rfl
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · funext C
    simp only [Function.comp_apply, hc]
    exact ((h C).convexHull_eq).symm
  · intro C
    have := congrFun h C
    simp only [Function.comp_apply, hc] at this
    rw [this]; exact convex_convexHull ℝ _
  · funext C
    simp only [Function.comp_apply, hc]
    apply le_antisymm
    · exact g.monotone (subset_convexHull ℝ C)
    · have h1 : convexHull ℝ C ⊆ g C := convexHull_min (g.le_closure C) (h C)
      calc g (convexHull ℝ C) ⊆ g (g C) := g.monotone h1
        _ = g C := g.idempotent C
  · intro C
    have := congrFun h (g C)
    simp only [Function.comp_apply, hc, g.idempotent] at this
    have h2 : convexHull ℝ (g C) ⊆ g C := by
      calc convexHull ℝ (g C) ⊆ g (convexHull ℝ (g C)) := g.le_closure _
        _ = g C := this.symm
    exact convexHull_eq_self.mp (le_antisymm h2 (subset_convexHull ℝ _))
