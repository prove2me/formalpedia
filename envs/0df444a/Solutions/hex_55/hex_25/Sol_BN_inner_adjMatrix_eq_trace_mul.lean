-- Prove2me | solution 1 for BN.inner_adjMatrix_eq_trace_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:44:31.639689+00:00
-- url     : https://prove2.me/submissions/fe2b893b-0cd3-450c-8884-90df59e1ba76

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum

set_option autoImplicit true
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
