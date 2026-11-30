-- Prove2me | solution 1 for Auto.aux_standardBumpMultiplier_iteratedDeriv_le_low
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:01:57.584127+00:00
-- url     : https://prove2.me/submissions/108e3bbb-a6e7-45f2-b1b1-d92dc4824ce9

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_f5.hex_e6.Thm_Auto_aux_standardBumpMultiplier_iteratedDeriv_le_zero
public import Theorems.hex_9e.hex_f8.Thm_Auto_aux_standardBumpMultiplier_iteratedDeriv_le_one
public import Theorems.hex_ca.hex_cd.Thm_Auto_aux_standardBumpMultiplier_iteratedDeriv_le_two

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (m N : ℕ) (hN : N ≤ 2) (xi : ℝ) :
    ‖iteratedDeriv N
      (fun u : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ m *
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) u) xi‖ ≤
      C_standardBumpPropertiesTilde m N := by
  interval_cases N
  · exact aux_standardBumpMultiplier_iteratedDeriv_le_zero m xi
  · exact aux_standardBumpMultiplier_iteratedDeriv_le_one m xi
  · exact aux_standardBumpMultiplier_iteratedDeriv_le_two m xi
end Auto
