-- Prove2me | solution 1 for Auto.planeRescale_integralFctKernel_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:33:53.38277+00:00
-- url     : https://prove2.me/submissions/32ae3912-9cb6-47b6-9c61-6878f96ca814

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
theorem _root_.solution
    (s : ℝ) (psi : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    aux_planeRescale s
      (fun v : RealPlane => integralFctKernel psi (WithLp.toLp 2 ![v.1, v.2]))
      (u 0, u 1) =
      aux_integralFctKernelAtScale s psi u := by
  unfold aux_planeRescale aux_integralFctKernelAtScale rescaled
  rfl
end Auto
