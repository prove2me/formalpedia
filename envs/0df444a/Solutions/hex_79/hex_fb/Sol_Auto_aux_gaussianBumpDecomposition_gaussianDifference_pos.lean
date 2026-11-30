-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_gaussianDifference_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:09:56.745574+00:00
-- url     : https://prove2.me/submissions/41838b1c-ccef-4086-9264-dd5c8a15e8f0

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
theorem _root_.solution {a b x : ℝ} (ha : 0 < a)
    (hab : 2 * a ≤ b) (hx : x ≠ 0) :
    0 < Auto.gaussian (a * x) - Auto.gaussian (b * x) := by
  have hab' : a < b := by linarith
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have habsq : a ^ 2 < b ^ 2 := by nlinarith
  have hsq : (a * x) ^ 2 < (b * x) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_lt_mul_of_pos_right habsq hx2
  apply sub_pos.mpr
  change Real.exp (-Real.pi * (b * x) ^ 2) < Real.exp (-Real.pi * (a * x) ^ 2)
  rw [Real.exp_lt_exp]
  nlinarith [Real.pi_pos]
end Auto
