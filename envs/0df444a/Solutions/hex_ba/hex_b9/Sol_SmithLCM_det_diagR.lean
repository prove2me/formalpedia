-- Prove2me | solution 1 for SmithLCM.det_diagR
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:24.876279+00:00
-- url     : https://prove2.me/submissions/94b089d4-0ec3-4922-b795-128bee92aaff

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM

set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]
namespace SmithLCM
theorem _root_.solution (N : ℕ) (g : ℕ → R) :
    (diagR N g).det = ∏ i : Fin N, g ((i : ℕ) + 1) := by
  simp [diagR, Matrix.det_diagonal]
end SmithLCM
