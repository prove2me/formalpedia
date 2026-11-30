-- Prove2me | solution 1 for Auto.aux_standardBumpRadius_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:29:56.580942+00:00
-- url     : https://prove2.me/submissions/03853604-8fb4-44c6-ba3a-464060f8cfd0

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_9c.Thm_Auto_aux_standardBumpRadius_pos

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (i : ℕ) : 0 ≤ aux_standardBumpRadius i :=
  (aux_standardBumpRadius_pos i).le
end Auto
