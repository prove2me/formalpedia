-- Prove2me | solution 1 for Auto.aux_C_faaDiBruno_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:47:48.378227+00:00
-- url     : https://prove2.me/submissions/631a8da8-75a2-42f6-8300-9250c5c0b990

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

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
    C_faaDiBruno 1 = 4 * C_derivativeEstimateForG 1 * C_gaussianBumpDecay 1 3 := by
  rw [C_faaDiBruno, if_neg (by norm_num)]
  rw [Fintype.sum_unique]
  simp only [OrderedFinpartition.default_eq]
  norm_num [OrderedFinpartition.atomic]
  ring
end Auto
