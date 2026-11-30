-- Prove2me | solution 1 for Auto.aux_liftLargeScaleSmoothing_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:06:01.95214+00:00
-- url     : https://prove2.me/submissions/1531fa45-0fec-4da8-a35d-e33cb3384239

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_d2.hex_4d.Thm_Auto_eLpNorm_liftPlaneKernel
public import Theorems.hex_c2.hex_87.Thm_Auto_lOneReduction
public import Theorems.hex_6a.hex_dd.Thm_Auto_aux_largeScaleSmoothing_memW0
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
    (D : ReductionData) (j : ℤ) :
    Tendsto (fun H : ℕ => eLpNorm
      (aux_liftPlaneKernel
        (aux_largeScaleSmoothing (D.kernel j) ((2 : ℝ) ^ H * D.a j))) 1 volume)
      atTop (nhds 0) := by
  have hscale : Tendsto (fun H : ℕ => (2 : ℝ) ^ H * D.a j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
      (aux_spacedSequence_pos D.a_spaced j)
  have hraw := (lOneReduction (D.kernel j) (D.kernel_memW0 j)
    (D.diagonal_cancellation j)).comp hscale
  convert hraw using 1
  funext H
  rw [eLpNorm_liftPlaneKernel _
    (aux_largeScaleSmoothing_memW0 (D.kernel j) (D.kernel_memW0 j)
      (mul_pos (pow_pos (by norm_num) _) (aux_spacedSequence_pos D.a_spaced j)))]
  rfl
end Auto
