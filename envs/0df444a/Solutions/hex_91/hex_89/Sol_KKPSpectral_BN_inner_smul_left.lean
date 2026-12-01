-- Prove2me | solution 1 for KKPSpectral.BN.inner_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:47:56.63182+00:00
-- url     : https://prove2.me/submissions/3b2630f0-4e8c-4352-85a5-ede3f2dc457c

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner

set_option autoImplicit true
@[expose] public section
public section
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
