-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_whitneySequence_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:40:12.426065+00:00
-- url     : https://prove2.me/submissions/e99af235-4c54-4dbb-b84d-3c84318bbc76

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_77.hex_74.Thm_Auto_aux_leftBumpOneShort_planeRescale_memW0
public import Theorems.hex_8d.hex_0a.Thm_Auto_aux_leftBumpOneShort_liftPlaneKernel_memW0

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (Psi : WhitneyKernelData) (a : ℤ → ℝ) (ha : SpacedSequence a) :
    ∀ j : ℤ, MemW0 (aux_whitneySequence Psi.kernel a j) := by
  intro j
  dsimp [aux_whitneySequence]
  exact aux_leftBumpOneShort_liftPlaneKernel_memW0 _
    (aux_leftBumpOneShort_planeRescale_memW0 _ Psi.kernel_memW0 (ha j).1)
end Auto
