-- Prove2me | solution 1 for Auto.aux_oneScaleWindowSequence_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:10:54.30193+00:00
-- url     : https://prove2.me/submissions/652de178-e712-4c1d-93fa-957bda6b29f7

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_9b.hex_bd.Thm_Auto_liftPlaneKernel_memW0
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 : SchwartzMap ℝ ℝ) :
    MemKernelSequence 1 (aux_oneScaleWindowSequence phi0 a) := by
  intro j
  change MemW0 (aux_liftPlaneKernel (aux_oneScaleWindowKernel phi0 a j))
  apply liftPlaneKernel_memW0
  unfold aux_oneScaleWindowKernel
  exact aux_memW0_sub
    (aux_memW0_tensorSquare _
      (aux_windowRescale_memW0 phi0 (aux_spacedSequence_pos ha (j - 1))))
    (aux_memW0_tensorSquare _
      (aux_windowRescale_memW0 phi0 (aux_spacedSequence_pos ha j)))
end Auto
