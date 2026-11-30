-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_whitneySequence_form_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:41:53.95097+00:00
-- url     : https://prove2.me/submissions/d2efb142-e1aa-4475-981e-53068e79e60b

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_54.hex_0e.Thm_Auto_aux_leftBumpOneShort_whitneySequence_memW0
public import Theorems.hex_0c.hex_6b.Thm_Auto_aux_leftBumpOneShort_planeRescale_positive
public import Theorems.hex_b6.hex_aa.Thm_Auto_aux_leftBumpOneShort_whitney_lift_positive
public import Theorems.hex_bf.hex_3c.Thm_Auto_formPos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (hn : 1 ≤ n) (Psi : WhitneyKernelData)
    (a : ℤ → ℝ) (ha : SpacedSequence a) (j : ℤ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    0 ≤ prismForm n 1 (by omega) hn (aux_whitneySequence Psi.kernel a j)
      (fun i x => F i x) := by
  apply formPos hn (aux_whitneySequence Psi.kernel a j)
  · exact aux_leftBumpOneShort_whitneySequence_memW0 Psi a ha j
  · dsimp [aux_whitneySequence]
    exact aux_leftBumpOneShort_whitney_lift_positive _
      (aux_leftBumpOneShort_planeRescale_positive Psi.kernel Psi.positive (ha j).1)
end Auto
