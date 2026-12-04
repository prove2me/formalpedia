-- Prove2me | solution 1 for TrustIPM.lemma_8
-- status  : ACCEPTED   (disprove)
-- author  : @fl-39
-- created : 2026-12-04T16:17:01.494993+00:00
-- url     : https://prove2.me/submissions/69b0ec80-1064-4150-b749-4a623a542d4d

import Mathlib
import Definitions.hex_a8.hex_31.Def_TrustIPM_trsModel
open scoped InnerProductSpace RealInnerProductSpace

open TrustIPM

theorem solution : ¬ (∀ {n : ℕ} (hn : 0 < n)
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hH : ∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ) (g : EuclideanSpace ℝ (Fin n)),
    (∀ (r : ℝ) (u : EuclideanSpace ℝ (Fin n)), 0 ≤ r → u ∈ Metric.closedBall 0 r →
        IsMinOn (trsModel H g) (Metric.closedBall 0 r) u →
        ∃ δ : ℝ, 0 ≤ δ ∧ δ * (‖u‖ - r) = 0 ∧ H u + δ • u = -g ∧
          ∀ v, 0 ≤ ⟪H v + δ • v, v⟫_ℝ) ∧
    (∀ (r δ : ℝ) (u : EuclideanSpace ℝ (Fin n)), 0 ≤ δ → ‖u‖ ≤ r → δ * (‖u‖ - r) = 0 →
        H u + δ • u = -g → (∀ v, 0 ≤ ⟪H v + δ • v, v⟫_ℝ) →
        u ∈ Metric.closedBall 0 r ∧ IsMinOn (trsModel H g) (Metric.closedBall 0 r) u) ∧
    (∀ (r δ : ℝ) (u : EuclideanSpace ℝ (Fin n)), 0 ≤ δ → ‖u‖ ≤ r → δ * (‖u‖ - r) = 0 →
        H u + δ • u = -g → (∀ v, 0 ≤ ⟪H v + δ • v, v⟫_ℝ) →
        trsValue H g r ≤ -(δ * r ^ 2) / 2) ∧
    (∀ r α : ℝ, 0 ≤ r → 0 ≤ α → α ≤ 1 →
        trsValue H g r ≤ trsValue H g (α * r) ∧ trsValue H g (α * r) ≤ α ^ 2 * trsValue H g r) ∧
    AntitoneOn (trsValue H g) (Set.Ici 0) ∧
    ContinuousOn (trsValue H g) (Set.Ici 0)) := by
  intro h
  let g : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have h1 := (h (n := 1) Nat.zero_lt_one 0 (by intro u v; simp) g).1
  have hmin : IsMinOn (trsModel (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) g)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (0 : ℝ)) (0 : EuclideanSpace ℝ (Fin 1)) := by
    intro v hv
    have hv0 : v = 0 := by simpa [Metric.mem_closedBall] using hv
    rw [hv0]
    exact le_refl (trsModel (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) g 0)
  obtain ⟨δ, _, _, hstat, _⟩ :=
    h1 0 0 (le_refl (0 : ℝ)) (Metric.mem_closedBall_self (le_refl (0 : ℝ))) hmin
  have hg0 : g = 0 := by
    simp only [zero_apply, smul_zero, add_zero] at hstat
    exact neg_eq_zero.mp hstat.symm
  have h10 : (1 : ℝ) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hg0
    simp [g] at this
  exact one_ne_zero h10
