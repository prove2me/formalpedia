-- Prove2me | solution 1 for Auto.aux_reduction_hzero_coordinate_change
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:50:15.10193+00:00
-- url     : https://prove2.me/submissions/956c681c-5005-464b-8987-b69162df4d1d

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
theorem _root_.solution {n : ℕ} (D : ReductionData)
    (j : ℤ) (w0 w1 : ℝ) :
    reductionNKernel n D 0 j (w0 - w1, w0 + w1) =
      ∫ p : ℝ, rhoKernel n D.a 0 j (w0 + p) *
        D.kernel j (-w1 - p, w1 - p) := by
  let f : ℝ → ℝ := fun x =>
    D.kernel j (w0 - w1 - x, w0 + w1 - x) * rhoKernel n D.a 0 j x
  calc
    reductionNKernel n D 0 j (w0 - w1, w0 + w1) = ∫ x : ℝ, f x := by
      rfl
    _ = ∫ p : ℝ, f (p + w0) := (integral_add_right_eq_self f w0).symm
    _ = ∫ p : ℝ, rhoKernel n D.a 0 j (w0 + p) *
        D.kernel j (-w1 - p, w1 - p) := by
      apply integral_congr_ae
      filter_upwards [] with p
      dsimp [f]
      ring_nf
end Auto
