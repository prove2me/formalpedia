-- Prove2me | solution 1 for Auto.aux_standardBumpComplex_fourier_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:10:47.368894+00:00
-- url     : https://prove2.me/submissions/b46b550b-6501-4c76-bb94-7846fc1af9e4

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d9.hex_57.Thm_Auto_aux_standardBump_weighted_norm_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))) := by
  apply Real.contDiff_fourier (N := ⊤)
  intro n _
  simpa only [Real.norm_eq_abs] using aux_standardBump_weighted_norm_integrable n
end Auto
