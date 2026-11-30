-- Prove2me | solution 1 for Auto.aux_twoBump_baseIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:20:31.125618+00:00
-- url     : https://prove2.me/submissions/c58156b6-5e71-4da6-b155-1a9dc16885c4

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_a7.hex_12.Thm_Auto_aux_twoBump_halfIntegral

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℝ) (hn : 1 < n) :
    ∫ x : ℝ, (1 + |x|) ^ (-n) = 2 / (n - 1) := by
  have habs := integral_comp_abs (f := fun x : ℝ => (1 + x) ^ (-n))
  rw [aux_twoBump_halfIntegral n hn] at habs
  convert habs using 1; ring
end Auto
