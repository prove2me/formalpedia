-- Prove2me | solution 1 for Auto.aux_norm_inverseFourier_le_integral_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:15:42.380125+00:00
-- url     : https://prove2.me/submissions/b2141b55-3cb5-4dce-aea0-9a6e6c1c2a75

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
theorem _root_.solution (zeta : ℝ → ℂ) (x : ℝ) :
    ‖FourierTransformInv.fourierInv zeta x‖ ≤ ∫ xi : ℝ, ‖zeta xi‖ := by
  rw [Real.fourierInv_eq]
  calc
    ‖∫ xi : ℝ, 𝐞 ⟪xi, x⟫ • zeta xi‖ ≤ ∫ xi : ℝ, ‖𝐞 ⟪xi, x⟫ • zeta xi‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ xi : ℝ, ‖zeta xi‖ := by
      apply integral_congr_ae
      filter_upwards [] with xi
      rw [Circle.norm_smul]
end Auto
