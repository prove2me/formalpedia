-- Prove2me | solution 2 for Auto.aux_standardBumpBaseDensity_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:56:59.689522+00:00
-- url     : https://prove2.me/submissions/25ec61e1-3d41-4e6b-a5e1-54a0caaee5af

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
theorem _root_.solution (t : ℝ) :
    0 ≤ aux_standardBumpBaseDensity t  := by
  unfold aux_standardBumpBaseDensity
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _


