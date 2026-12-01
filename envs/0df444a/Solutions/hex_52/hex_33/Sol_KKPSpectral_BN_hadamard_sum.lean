-- Prove2me | solution 1 for KKPSpectral.BN.hadamard_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:48:32.339313+00:00
-- url     : https://prove2.me/submissions/e9f5b8d2-b07e-477c-9108-bec96ddda40c

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] BN.posPart_apply

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution {ι : Type*} (s : Finset ι) (f : ι → Matrix m n ℝ)
    (Y : Matrix m n ℝ) : (∑ i ∈ s, f i) ⊙ Y = ∑ i ∈ s, f i ⊙ Y := by
  ext i j
  simp [hadamard_apply, Matrix.sum_apply, Finset.sum_mul]
end BN
