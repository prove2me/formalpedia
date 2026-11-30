-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.scenario_ellipsoid_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:15:31.557516+00:00
-- url     : https://prove2.me/submissions/d03cf157-08c7-4d96-ab01-f39f74efb567

import Mathlib

theorem solution {n : ℕ} :
    (∀ (k : ℕ) (ps : Fin (k + 1) → Fin n → ℝ), (∀ s, ps s ∈ stdSimplex ℝ (Fin n)) →
      let S : Set (Fin n → ℝ) := convexHull ℝ (Set.range ps)
      S.Nonempty ∧ IsClosed S ∧ S ⊆ stdSimplex ℝ (Fin n)) ∧
    (∀ (q : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ), q ∈ stdSimplex ℝ (Fin n) →
      let S : Set (Fin n → ℝ) :=
        {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ i, ∑ j, (p i - q i) * H i j * (p j - q j) ≤ ρ ^ 2}
      q ∈ S ∧ IsClosed S ∧ S ⊆ stdSimplex ℝ (Fin n)) := by
  constructor
  · intro k ps hps S
    refine ⟨⟨ps 0, subset_convexHull ℝ _ ⟨0, rfl⟩⟩, ?_, ?_⟩
    · exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range ps)).isClosed
    · exact convexHull_min (Set.range_subset_iff.mpr hps) (convex_stdSimplex ℝ (Fin n))
  · intro q H ρ hq S
    refine ⟨⟨hq, ?_⟩, ?_, fun p hp => hp.1⟩
    · simp [sq_nonneg]
    · have hc : Continuous fun p : Fin n → ℝ => ∑ i, ∑ j, (p i - q i) * H i j * (p j - q j) := by
        fun_prop
      exact (isClosed_stdSimplex ℝ (Fin n)).inter (isClosed_le hc continuous_const)
