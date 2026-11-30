-- Prove2me | solution 1 for volume_posSimplexFin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:15.650033+00:00
-- url     : https://prove2.me/submissions/48f9f439-959a-40fd-91e9-8df1e1b23725

module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
public import Theorems.hex_e7.hex_28.Thm_volume_posSimplexFin_zero
public import Theorems.hex_a9.hex_25.Thm_volume_posSimplexFin_succ

set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section
theorem _root_.solution (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    volume (posSimplexFin n r) = ENNReal.ofReal r ^ n / Nat.factorial n := by
  revert r
  induction n with
  | zero => intro r hr; exact volume_posSimplexFin_zero r hr
  | succ n ih =>
      intro r hr
      exact volume_posSimplexFin_succ n ih r hr
