-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpDecay_two_four_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:07:16.439485+00:00
-- url     : https://prove2.me/submissions/4fbb13cb-0ec2-417f-a43e-56620f66d1b9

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
    C_gaussianBumpDecay 2 4 = 45600 := by
  unfold C_gaussianBumpDecay
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one]
  change Real.rpow 114 1 * Real.rpow 20 2 = 45600
  norm_num [Real.rpow_natCast]
end Auto
