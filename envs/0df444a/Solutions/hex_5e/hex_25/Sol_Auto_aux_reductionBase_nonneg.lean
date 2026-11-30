-- Prove2me | solution 1 for Auto.aux_reductionBase_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:54:23.191576+00:00
-- url     : https://prove2.me/submissions/1e3d81a2-7250-414b-8873-2416c8506d49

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
    0 ≤ aux_reductionBase n D h j x := by
  exact abs_nonneg _
end Auto
