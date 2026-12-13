-- Prove2me | solution 2 for measurableSet_posSimplexFin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:58.327515+00:00
-- url     : https://prove2.me/submissions/1e8f40c8-47c3-44ba-8d78-a8429f7fa055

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
theorem solution (n : ℕ) (r : ℝ) :
    MeasurableSet (posSimplexFin n r) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold posSimplexFin; first | fun_prop | continuity | measurability | simp_all | aesop)
