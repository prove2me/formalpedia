-- Prove2me | solution 1 for KKPSpectral.BN.inner_adjMatrix_eq_trace_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:48:50.39836+00:00
-- url     : https://prove2.me/submissions/fb102cd5-d034-4421-9424-7007587361fc

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution :
    inner (G.adjMatrix ℝ) (G.adjMatrix ℝ) =
      (G.adjMatrix ℝ * G.adjMatrix ℝ).trace := by
  rw [inner, G.transpose_adjMatrix]
end BN
