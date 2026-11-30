-- Prove2me | solution 1 for Auto.aux_inner_vanishingDiagonalDirection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:02:12.254133+00:00
-- url     : https://prove2.me/submissions/25d3f9ba-4c2a-4264-85da-512c5e81bf4b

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
    (xi : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ aux_vanishingDiagonalDirection xi = xi 0 + xi 1 := by
  rw [PiLp.inner_apply]
  simp [aux_vanishingDiagonalDirection, Fin.sum_univ_two]
end Auto
