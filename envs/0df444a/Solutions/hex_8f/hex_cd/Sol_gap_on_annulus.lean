-- Prove2me | solution 1 for gap_on_annulus
-- status  : ACCEPTED   (disprove)
-- author  : @Secousses
-- created : 2026-12-13T01:19:00.7109+00:00
-- url     : https://prove2.me/submissions/2bdac5d8-af7c-4dc6-b667-b7aad00cb3a9

import Mathlib
import Definitions.hex_c3.hex_26.Def_ShorNonsmooth_Stochastic_StochasticSubgradientMethod
import Definitions.hex_9f.hex_a8.Def_ShorNonsmooth_SubgradMethod_SubgradientMethod
open Filter Topology
open scoped RealInnerProductSpace
open ShorNonsmooth.Stochastic
open ShorNonsmooth.SubgradMethod

theorem solution : ¬ (∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ MinSet f)
    (r R : ℝ) (hr : 0 < r),
    ∃ c : ℝ, 0 < c ∧ ∀ w, r ≤ ‖w - z‖ → ‖w - z‖ ≤ R → f w - f z ≥ c) := by
  intro h
  obtain ⟨c, hc, hw⟩ := @h 1 (fun _ => 0) (convexOn_const 0 convex_univ) 0
    (by intro y; exact le_refl _) 1 1 one_pos
  have h1 : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) - 0‖ = 1 := by simp
  have := hw (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) h1.ge h1.le
  simp at this
  linarith
