-- Prove2me | solution 3 for Auto.phiFourSchwartz_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:24.959576+00:00
-- url     : https://prove2.me/submissions/05e29d70-b96e-4d09-86e4-2a72618e863c

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
theorem solution (b : windowBasedBumpFunctions) (k : ℤ) (x : ℝ) :
    phiFourSchwartz b k x = windowBasedBumpFunctions.phiFour b k x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold phiFourSchwartz; try unfold windowBasedBumpFunctions.phiFour; first | rfl | simp_all | ring | omega | grind | aesop)
