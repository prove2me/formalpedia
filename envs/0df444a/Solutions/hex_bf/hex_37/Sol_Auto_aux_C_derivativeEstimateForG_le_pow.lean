-- Prove2me | solution 1 for Auto.aux_C_derivativeEstimateForG_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:10:27.536349+00:00
-- url     : https://prove2.me/submissions/b549512d-a568-4814-8e7d-1f88b161c7cf

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8a.hex_1f.Thm_Auto_aux_factorial_le_two_pow_sq
public import Theorems.hex_3f.hex_6c.Thm_Auto_aux_C_derivativeEstimateForG_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N q : ℕ) (hq : q ≤ N) :
    C_derivativeEstimateForG q ≤ (2 : ℝ) ^ (N ^ 2 + 2 * N + 2) := by
  calc
    C_derivativeEstimateForG q ≤ (q.factorial : ℝ) * (3 : ℝ) ^ (q + 1) :=
      aux_C_derivativeEstimateForG_le q
    _ ≤ (2 : ℝ) ^ (q ^ 2) * (4 : ℝ) ^ (q + 1) := by
      apply mul_le_mul
      · exact_mod_cast aux_factorial_le_two_pow_sq q
      · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      · positivity
      · positivity
    _ = (2 : ℝ) ^ (q ^ 2 + 2 * (q + 1)) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    _ ≤ (2 : ℝ) ^ (N ^ 2 + 2 * N + 2) := by
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith
end Auto
