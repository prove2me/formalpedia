-- Prove2me | solution 1 for Auto.liftPlaneEquiv_measurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:59:31.204736+00:00
-- url     : https://prove2.me/submissions/5bdfe6b1-36a4-4b28-b2fa-4506a4a090b6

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
theorem _root_.solution :
    MeasurePreserving liftPlaneEquiv volume volume := by
  change MeasurePreserving
    (Prod.map (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ))
      (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ))) volume volume
  simpa only [Measure.volume_eq_prod] using
    (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).prod
      (volume_preserving_piUnique (fun _ : Fin 1 => ℝ))
end Auto
