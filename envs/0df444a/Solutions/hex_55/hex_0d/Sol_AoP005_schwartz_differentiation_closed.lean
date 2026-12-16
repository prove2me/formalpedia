-- Prove2me | solution 1 for AoP005.schwartz_differentiation_closed
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:35:25.39548+00:00
-- url     : https://prove2.me/submissions/d8c4949d-e9f2-4ecb-8a08-fcb0585246bd

import Mathlib
namespace AoP005
theorem _root_.solution (n : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∃ g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ, ∀ x, g x = fderiv ℝ (⇑f) x v := by
  exact ⟨SchwartzMap.evalCLM ℝ (EuclideanSpace ℝ (Fin n)) ℂ v (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin n)) ℂ f),
    fun x => by rw [SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply]⟩
end AoP005
