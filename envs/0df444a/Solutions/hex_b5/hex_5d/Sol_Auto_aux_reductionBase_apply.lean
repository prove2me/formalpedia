-- Prove2me | solution 1 for Auto.aux_reductionBase_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:53:35.510293+00:00
-- url     : https://prove2.me/submissions/3c873c97-a6da-4614-b27a-ce384742d2b2

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (D : ReductionData) (h : ℕ) (j : ℤ)
    (x : RealVector 1 × RealVector 1) :
    aux_reductionBase n D h j x = |reductionNKernel n D h j (x.1 0, x.2 0)| := rfl
end Auto
