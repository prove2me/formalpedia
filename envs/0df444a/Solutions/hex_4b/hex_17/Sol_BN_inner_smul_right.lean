-- Prove2me | solution 1 for BN.inner_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:54:12.004517+00:00
-- url     : https://prove2.me/submissions/44971a20-70f6-4e0f-9a15-7a2c64a27804

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
variable [Fintype n]
namespace BN
theorem _root_.solution (r : ℝ) (B C : Matrix n n ℝ) :
    inner B (r • C) = r * inner B C := by
  simp [inner, Matrix.mul_smul, trace_smul, smul_eq_mul]
end BN
