-- Prove2me | solution 1 for Auto.aux_fourier_standardBumpComplexFiniteDensity_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:37:18.34711+00:00
-- url     : https://prove2.me/submissions/e2867a49-147d-4529-8eca-ff71e513a808

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_36.hex_32.Thm_Auto_aux_standardBumpComplexIntervalIndicator_integrable
public import Theorems.hex_ad.hex_23.Thm_Auto_aux_standardBumpComplexFiniteDensity_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (x : ℝ) :
    𝓕 (aux_standardBumpComplexFiniteDensity n) x =
      𝓕 (aux_standardBumpComplexIntervalIndicator (3 / 4)) x *
        ∏ i ∈ Finset.range n,
          𝓕 (fun t : ℝ => (2 * aux_standardBumpRadius i : ℂ)⁻¹ *
            aux_standardBumpComplexIntervalIndicator (aux_standardBumpRadius i) t) x := by
  induction n with
  | zero => simp [aux_standardBumpComplexFiniteDensity]
  | succ n ih =>
      rw [aux_standardBumpComplexFiniteDensity,
        Real.fourier_mul_convolution_eq (aux_standardBumpComplexFiniteDensity_integrable n)
          ((aux_standardBumpComplexIntervalIndicator_integrable _).const_mul _) x,
        ih, Finset.prod_range_succ]
      ring
end Auto
