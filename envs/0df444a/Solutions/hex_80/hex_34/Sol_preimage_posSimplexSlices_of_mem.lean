-- Prove2me | solution 1 for preimage_posSimplexSlices_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:03.196773+00:00
-- url     : https://prove2.me/submissions/7bab4e6a-3f8d-4e2a-bea0-cca11b58871c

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
theorem _root_.solution {α : Type*} [Fintype α]
    (i : α) (r t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) r) :
    Prod.mk t ⁻¹' posSimplexSlices i r = posSimplex {j : α // j ≠ i} (r - t) := by
  classical
  ext x
  simp only [posSimplexSlices, posSimplex, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hx0, hs⟩
    exact ⟨hx0, by linarith⟩
  · rintro ⟨hx0, hs⟩
    exact ⟨ht.1, hx0, by linarith⟩
