-- Prove2me | solution 1 for Auto.thetaTildeFourier_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:51.619463+00:00
-- url     : https://prove2.me/submissions/5de213a9-aa22-446e-a75c-bd1ca867374e

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_3d.hex_a4.Thm_Auto_aux_thetaTildeFourier_deriv_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (m : ℕ) (hm : m ≤ 3) (xi : ℝ) :
    ‖iteratedDeriv m (FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) xi‖ ≤
      (2 : ℝ) ^ 14 * C_uniPair := by
  simpa [aux_thetaTildeFourier] using
    aux_thetaTildeFourier_deriv_bound b m hm xi
end Auto
