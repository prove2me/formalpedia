-- Prove2me | solution 1 for KKPSpectral.BN.posPart_eq_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:49:26.226673+00:00
-- url     : https://prove2.me/submissions/3ecc85aa-3520-461a-81c0-b761d23a08c8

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
theorem _root_.solution (X : Matrix m n ℝ) {i : m} {j : n}
    (h : 0 ≤ X i j) : posPart X i j = X i j :=
  max_eq_left h
end BN
