-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_tendsto_fourier_standardBump
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:07:09.38326+00:00
-- url     : https://prove2.me/submissions/3b55d9cc-21e6-4fef-b631-7832eb81ef34

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_72.hex_b6.Thm_Auto_aux_fourier_standardBumpFinite_succ_eq_density
public import Theorems.hex_69.hex_1e.Thm_Auto_aux_fourier_standardBumpFinite_succ_tendsto

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (xi : ℝ) :
    Tendsto (fun n : ℕ => (aux_standardBumpFiniteDensity (n + 1) xi : ℂ))
      atTop (nhds (𝓕 (fun x : ℝ => (standardBump x : ℂ)) xi)) := by
  simpa only [aux_fourier_standardBumpFinite_succ_eq_density] using
    aux_fourier_standardBumpFinite_succ_tendsto xi
end Auto
