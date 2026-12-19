-- Prove2me | solution 2 for AirrW2NonnegSpectra.nonneg_trace_ge_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:54:19.607942+00:00
-- url     : https://prove2.me/submissions/73aaa9d2-fbb6-4b92-a592-de01d559c912

import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_04.hex_2b.Def_AirrW2NonnegSpectra

open Matrix Polynomial Finset
open AirrW2NonnegSpectra

theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsNonnegMatrix A) :
    0 ≤ A.trace := by
  unfold Matrix.trace Matrix.diag
  exact Finset.sum_nonneg (fun i _ => hA i i)
