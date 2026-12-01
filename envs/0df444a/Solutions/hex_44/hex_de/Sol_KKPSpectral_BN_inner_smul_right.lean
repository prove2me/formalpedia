-- Prove2me | solution 1 for KKPSpectral.BN.inner_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:47:58.562158+00:00
-- url     : https://prove2.me/submissions/bc2954ac-7eca-4a59-8a60-beb870d6fe35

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
    inner B (r • C) = r * inner B C := by
  simp [inner, Matrix.mul_smul, trace_smul, smul_eq_mul]
end BN
