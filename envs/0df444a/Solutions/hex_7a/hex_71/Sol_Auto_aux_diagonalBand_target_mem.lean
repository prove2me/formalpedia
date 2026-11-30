-- Prove2me | solution 1 for Auto.aux_diagonalBand_target_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:06:35.626246+00:00
-- url     : https://prove2.me/submissions/594c3860-5afd-4ce7-8896-bed3b8a46944

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_9b.hex_bd.Thm_Auto_liftPlaneKernel_memW0

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) :
    MemKernelSequence 1 (fun j => aux_liftPlaneKernel (D.kernel j)) := by
  intro j
  exact liftPlaneKernel_memW0 _ (D.kernel_memW0 j)
end Auto
