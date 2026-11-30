-- Prove2me | solution 1 for Auto.aux_gaussianBumpEstimate_qpow_eq_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:21:38.892675+00:00
-- url     : https://prove2.me/submissions/59d0d121-1868-4af9-8e4c-dc3043ffe0fe

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ N = Real.rpow (2 * Real.pi) (-(N : ℝ)) := by
  calc
    ((2 * Real.pi)⁻¹ : ℝ) ^ N = Real.rpow ((2 * Real.pi)⁻¹) (N : ℝ) :=
      (Real.rpow_natCast ((2 * Real.pi)⁻¹) N).symm
    _ = (Real.rpow (2 * Real.pi) (N : ℝ))⁻¹ :=
      Real.inv_rpow (by positivity : 0 ≤ 2 * Real.pi) (N : ℝ)
    _ = Real.rpow (2 * Real.pi) (-(N : ℝ)) :=
      (Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi) (N : ℝ)).symm
end Auto
