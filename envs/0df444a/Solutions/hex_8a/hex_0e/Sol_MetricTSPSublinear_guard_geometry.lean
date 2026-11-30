-- Prove2me | solution 1 for MetricTSPSublinear.guard_geometry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:09:33.496397+00:00
-- url     : https://prove2.me/submissions/a13c0004-e82c-4ae5-b56a-b927ebea027a

import Mathlib

theorem solution {X : Type} [PseudoMetricSpace X] (r lam ℓ : ℝ) :
    (∀ (e p q : X), ℓ ≤ dist e p → dist q e ≤ lam * r → 2 * (lam * r) < ℓ → lam * r < dist q p) ∧
    (∀ (p1 p2 qv qx : ℝ), 0 ≤ r → p1 + 3 * r ≤ qv → qv ≤ p2 - 3 * r → |qx - qv| ≤ r →
      p1 + 2 * r ≤ qx ∧ qx ≤ p2 - 2 * r ∧ p1 ≤ qx ∧ qx ≤ p2) := by
  refine ⟨?_, ?_⟩
  · intro e p q hep hqe hl
    have := dist_triangle e q p
    rw [dist_comm e q] at this
    linarith
  · intro p1 p2 qv qx hr h1 h2 h3
    have := abs_le.1 h3
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
