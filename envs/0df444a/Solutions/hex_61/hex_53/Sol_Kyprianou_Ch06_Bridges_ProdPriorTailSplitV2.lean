-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdPriorTailSplitV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:20:51.488428+00:00
-- url     : https://prove2.me/submissions/094cb35b-8320-4f88-a481-a6526b961e8d

import Mathlib
open MeasureTheory
set_option autoImplicit false
theorem solution (E : Type) [MeasurableSpace E] (mu : Measure (NNReal × E)) (s : NNReal)
    (hMeas : MeasurableSet {a : NNReal × E | s < a.1}) :
    mu = mu.restrict {a : NNReal × E | a.1 ≤ s} + mu.restrict {a : NNReal × E | s < a.1} := by
  have hDisj : Disjoint {a : NNReal × E | a.1 ≤ s} {a : NNReal × E | s < a.1} := by
    apply Set.disjoint_left.mpr
    intro x hx1 hx2
    have h1p : x.1 ≤ s := hx1
    have h2p : s < x.1 := hx2
    exact (not_lt_of_ge h1p) h2p
  have hUnion : {a : NNReal × E | a.1 ≤ s} ∪ {a : NNReal × E | s < a.1} = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    show x.1 ≤ s ∨ s < x.1
    rcases lt_or_ge x.1 s with h | h
    · exact Or.inl (le_of_lt h)
    · rcases eq_or_lt_of_le h with h2 | h2
      · exact Or.inl (h2 ▸ le_rfl)
      · exact Or.inr h2
  have hRestrictUniv : mu.restrict (Set.univ : Set (NNReal × E)) = mu := by simp
  calc mu = mu.restrict (Set.univ : Set (NNReal × E)) := hRestrictUniv.symm
    _ = mu.restrict ({a : NNReal × E | a.1 ≤ s} ∪ {a : NNReal × E | s < a.1}) := by rw [hUnion]
    _ = mu.restrict {a : NNReal × E | a.1 ≤ s} + mu.restrict {a : NNReal × E | s < a.1} :=
        mu.restrict_union hDisj hMeas
