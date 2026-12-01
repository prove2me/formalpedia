-- Prove2me | solution 1 for KKPSpectral.BN.posSemidef_diagonal_mul_mul_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:47:52.827243+00:00
-- url     : https://prove2.me/submissions/1e91f34d-32da-43eb-a4df-7b228c8821f4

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
namespace BN
theorem _root_.solution [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℝ} (hY : Y.PosSemidef) (v : n → ℝ) :
    (diagonal v * Y * diagonal v).PosSemidef := by
  have h := hY.mul_mul_conjTranspose_same (diagonal v)
  rwa [conjTranspose_eq_transpose_of_trivial, diagonal_transpose] at h
end BN
