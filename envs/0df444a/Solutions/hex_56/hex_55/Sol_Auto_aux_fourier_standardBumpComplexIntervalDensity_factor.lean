-- Prove2me | solution 1 for Auto.aux_fourier_standardBumpComplexIntervalDensity_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:21:45.116863+00:00
-- url     : https://prove2.me/submissions/9cafdfc5-62e7-4d25-a974-eb8ad70df851

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_9c.Thm_Auto_aux_standardBumpRadius_pos
public import Theorems.hex_9a.hex_5d.Thm_Auto_aux_fourier_standardBumpComplexIntervalDensity

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (i : ℕ) (x : ℝ) :
    𝓕 (fun t : ℝ => (2 * aux_standardBumpRadius i : ℂ)⁻¹ *
      aux_standardBumpComplexIntervalIndicator (aux_standardBumpRadius i) t) x =
      (Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) : ℂ) := by
  rw [aux_fourier_standardBumpComplexIntervalDensity _ x (aux_standardBumpRadius_pos i)]
  congr 1
  simp only [aux_standardBumpRadius]
  ring_nf
end Auto
