-- Prove2me | solution 1 for BN.inner_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:24:36.648332+00:00
-- url     : https://prove2.me/submissions/6ba57480-5eda-4d75-ab8f-e953169c6871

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
    inner (r • B) C = r * inner B C := by
  simp [inner, transpose_smul, smul_mul, trace_smul, smul_eq_mul]
end BN
