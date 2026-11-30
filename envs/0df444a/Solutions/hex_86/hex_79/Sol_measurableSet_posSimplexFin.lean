-- Prove2me | solution 1 for measurableSet_posSimplexFin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:32.34294+00:00
-- url     : https://prove2.me/submissions/7bc4ee79-b7a6-47a4-a4d3-7b7255262f1c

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
theorem _root_.solution (n : ℕ) (r : ℝ) :
    MeasurableSet (posSimplexFin n r) := by
  have hsum : Measurable (fun x : Fin n → ℝ => ∑ i, x i) := by fun_prop
  change MeasurableSet ({x : Fin n → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ r})
  have h := (MeasurableSet.iInter fun i => measurableSet_le
    (measurable_const : Measurable fun _ : Fin n → ℝ => (0 : ℝ))
    (measurable_pi_apply i)).inter
      (measurableSet_le hsum (measurable_const : Measurable fun _ : Fin n → ℝ => r))
  convert h using 1; ext x; simp
