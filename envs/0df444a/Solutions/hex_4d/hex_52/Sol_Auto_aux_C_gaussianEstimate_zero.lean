-- Prove2me | solution 1 for Auto.aux_C_gaussianEstimate_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:34:05.365964+00:00
-- url     : https://prove2.me/submissions/b359bb70-f657-4e97-8d96-1a32ffe79e7a

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_de.hex_04.Thm_Auto_aux_exp_pi_lt_128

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
    C_gaussianEstimate 0 ≤ (2 : ℝ) ^ (7 * (0 + 1) ^ 2) := by
  simpa [C_gaussianEstimate] using (le_of_lt aux_exp_pi_lt_128)
end Auto
