-- Prove2me | solution 1 for posSimplex_eq_empty_of_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:22:04.667195+00:00
-- url     : https://prove2.me/submissions/b38f77b6-bb03-463d-b9fc-5df170c63429

module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic

set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section
theorem _root_.solution {α : Type*} [Fintype α] {r : ℝ} (hr : r < 0) :
    posSimplex α r = ∅ := by
  ext x
  constructor
  · intro ⟨hx0, hs⟩
    have : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx0 i
    linarith
  · intro h
    exact h.elim
