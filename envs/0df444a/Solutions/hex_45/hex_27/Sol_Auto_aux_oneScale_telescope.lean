-- Prove2me | solution 1 for Auto.aux_oneScale_telescope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:08:26.886161+00:00
-- url     : https://prove2.me/submissions/9df88d8d-7376-4cb7-948e-8c9ce36b6e3f

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℝ) (a : ℤ → ℝ) :
    ∀ J y, (∑ j ∈ Finset.range J,
      aux_oneScaleWindowSequence phi a (j : ℤ) y) =
        aux_liftPlaneKernel (tensorSquare (aux_windowRescale phi (a (-1)))) y -
          aux_liftPlaneKernel (tensorSquare (aux_windowRescale phi (a ((J : ℤ) - 1)))) y := by
  intro J y
  have htel := Finset.sum_range_sub'
    (fun i : ℕ => aux_liftPlaneKernel
      (tensorSquare (aux_windowRescale phi (a ((i : ℤ) - 1)))) y) J
  convert htel using 1 <;>
    simp only [aux_oneScaleWindowSequence, aux_oneScaleWindowKernel,
      aux_liftPlaneKernel] <;>
    push_cast <;> ring_nf
end Auto
