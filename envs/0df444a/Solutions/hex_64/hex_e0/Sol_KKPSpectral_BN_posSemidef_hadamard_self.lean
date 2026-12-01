-- Prove2me | solution 1 for KKPSpectral.BN.posSemidef_hadamard_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:51:12.309196+00:00
-- url     : https://prove2.me/submissions/b4b42f19-5122-4a14-b2d2-67b0653fff5c

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Theorems.hex_7b.hex_bc.Thm_KKPSpectral_BN_posSemidef_hadamard

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) : (X ⊙ X).PosSemidef :=
  posSemidef_hadamard hX hX
end BN
