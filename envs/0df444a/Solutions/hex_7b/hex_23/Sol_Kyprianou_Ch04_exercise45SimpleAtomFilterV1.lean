-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45SimpleAtomFilterV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:39:37.154321+00:00
-- url     : https://prove2.me/submissions/ce5082a6-e754-49cc-924d-93dce3c370ba

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Classical
set_option autoImplicit false

/-- A finite atomic representation with zero-one masses has a unit-atom representation. -/
theorem solution (μ : Measure (ℝ × ℝ)) (S : Finset (ℝ × ℝ))
    (hS : μ = ∑ p ∈ S, μ {p} • Measure.dirac p)
    (hUnit : ∀ p : ℝ × ℝ, μ {p} = 0 ∨ μ {p} = 1) :
    ∃ F : Finset (ℝ × ℝ),
      (∀ p, p ∈ F ↔ μ {p} = 1) ∧
      μ = ∑ p ∈ F, Measure.dirac p := by
  classical
  let F := S.filter (fun p => μ {p} = 1)
  have hMem (p : ℝ × ℝ) : p ∈ F ↔ μ {p} = 1 := by
    simp only [F,Finset.mem_filter]
    refine ⟨And.right,fun hp => ⟨?_,hp⟩⟩
    by_contra hn
    have hzero : μ {p} = 0 := by
      conv_lhs => rw [hS]
      rw [Measure.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro q hq
      have hne : p ≠ q := fun h => hn (h ▸ hq)
      simp [Measure.smul_apply,Measure.dirac_apply',hne,Ne.symm hne]
    simp [hzero] at hp
  have hEq : μ = ∑ p ∈ F, Measure.dirac p := by
    calc
      μ = ∑ p ∈ S, μ {p} • Measure.dirac p := hS
      _ = ∑ p ∈ F, Measure.dirac p := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        rcases hUnit p with hp | hp <;> simp [hp]
  exact ⟨F,hMem,hEq⟩
