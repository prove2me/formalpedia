-- Prove2me | solution 1 for Auto.aux_C_derivativeEstimateForG_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:10:08.324052+00:00
-- url     : https://prove2.me/submissions/da980718-b406-42ee-b111-d544043a0097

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
theorem _root_.solution (N : ℕ) :
    0 ≤ C_derivativeEstimateForG N := by
  unfold C_derivativeEstimateForG
  apply mul_nonneg
  · positivity
  · apply Real.rpow_nonneg
    have hexp : Real.exp (-3 * Real.pi / 16) < 1 := by
      rw [← Real.exp_zero, Real.exp_lt_exp]
      nlinarith [Real.pi_pos]
    linarith
end Auto
