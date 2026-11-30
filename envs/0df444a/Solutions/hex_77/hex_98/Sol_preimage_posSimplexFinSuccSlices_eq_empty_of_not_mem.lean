-- Prove2me | solution 1 for preimage_posSimplexFinSuccSlices_eq_empty_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:42.776661+00:00
-- url     : https://prove2.me/submissions/6f5c6db6-7bf7-4410-8139-703cac269821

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
theorem _root_.solution
    (n : ℕ) (r t : ℝ) (ht : t ∉ Set.Icc (0 : ℝ) r) :
    Prod.mk t ⁻¹' posSimplexFinSuccSlices n r = ∅ := by
  ext x
  simp only [posSimplexFinSuccSlices, Set.mem_preimage, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨ht0, hx0, hs⟩
  apply ht
  refine ⟨ht0, ?_⟩
  have hs0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx0 i
  linarith
