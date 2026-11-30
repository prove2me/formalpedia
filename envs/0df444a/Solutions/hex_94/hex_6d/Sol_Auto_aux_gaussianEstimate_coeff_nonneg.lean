-- Prove2me | solution 1 for Auto.aux_gaussianEstimate_coeff_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:57:27.248726+00:00
-- url     : https://prove2.me/submissions/7d4612e0-60da-4ced-9829-09398406e2b7

import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Tactic

set_option autoImplicit true
section
section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
theorem _root_.solution (n l : ℕ) :
    0 ≤ aux_gaussianEstimate_coeff n l  := by
  unfold aux_gaussianEstimate_coeff
  have := Real.pi_pos
  positivity


