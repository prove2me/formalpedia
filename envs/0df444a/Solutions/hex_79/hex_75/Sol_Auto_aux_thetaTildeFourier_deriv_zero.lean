-- Prove2me | solution 1 for Auto.aux_thetaTildeFourier_deriv_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:11.940001+00:00
-- url     : https://prove2.me/submissions/6c6e7af2-45c5-42b9-95b4-b3219863731e

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_d1.hex_2b.Thm_Auto_aux_thetaTildeFourier_formula

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (xi : ℝ) :
    iteratedDeriv 0 (aux_phiThreeBC.C b) xi =
      (2 * Real.pi * Complex.I * (xi : ℂ)) * aux_thetaTildeFourier b xi := by
  rw [aux_thetaTildeFourier_formula]
  rfl
end Auto
