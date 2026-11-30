-- Prove2me | solution 1 for Auto.aux_thetaTilde_linearComplex_mul_norm_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:11.479931+00:00
-- url     : https://prove2.me/submissions/eb102da5-09fa-4c02-83f2-270b13da5b27

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_7a.hex_62.Thm_Auto_aux_thetaTilde_frequencyAnnulus_abs_lower
public import Theorems.hex_71.hex_8a.Thm_Auto_aux_thetaTilde_linearComplex_norm

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution {xi : ℝ}
    (hxi : xi ∈ aux_frequencyAnnulus) :
    1 ≤ ‖2 * Real.pi * Complex.I * (xi : ℂ)‖ := by
  rw [norm_mul, aux_thetaTilde_linearComplex_norm, Complex.norm_real,
    Real.norm_eq_abs]
  have hlow := aux_thetaTilde_frequencyAnnulus_abs_lower hxi
  nlinarith [Real.two_le_pi]
end Auto
