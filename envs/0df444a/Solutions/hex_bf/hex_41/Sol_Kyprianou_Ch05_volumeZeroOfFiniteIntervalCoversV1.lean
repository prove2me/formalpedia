-- Prove2me | solution 1 for Kyprianou.Ch05.volumeZeroOfFiniteIntervalCoversV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:34:37.494553+00:00
-- url     : https://prove2.me/submissions/76cdbe33-bbe8-4b71-8cd9-c8813fe7e968

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Lebesgue nullity from finite interval covers. -/
theorem solution
    (K : Set ℝ)
    (h : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (n : ℕ) (a b : Fin n → ℝ),
        K ⊆ ⋃ i, Icc (a i) (b i) ∧
        (∑ i, volume (Icc (a i) (b i))) ≤ ε) :
    volume K = 0 := by
  by_contra hn
  have hp : 0 < volume K := pos_iff_ne_zero.mpr hn
  obtain ⟨ε, hε, hlt⟩ := exists_between hp
  obtain ⟨n, a, b, hcover, hbudget⟩ := h ε hε
  have hb : volume K ≤ ∑ i, volume (Icc (a i) (b i)) := by
    calc
      volume K ≤ volume (⋃ i, Icc (a i) (b i)) := measure_mono hcover
      _ ≤ ∑' i, volume (Icc (a i) (b i)) := measure_iUnion_le _
      _ = _ := by rw [tsum_fintype]
  exact (not_lt_of_ge (hb.trans hbudget)) hlt

