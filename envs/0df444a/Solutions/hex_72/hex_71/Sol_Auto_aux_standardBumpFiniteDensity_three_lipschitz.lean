-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_three_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:14:49.8425+00:00
-- url     : https://prove2.me/submissions/2f4e2ac8-c5fe-4037-a486-a617c0cebf77

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8d.hex_fa.Thm_Auto_aux_standardBumpFiniteDensity_succ_hasDerivAt
public import Theorems.hex_b2.hex_d9.Thm_Auto_aux_standardBumpFiniteDensity_three_deriv_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x y : ℝ) :
    |aux_standardBumpFiniteDensity 3 x - aux_standardBumpFiniteDensity 3 y| ≤
      8 * |x - y| := by
  have hNN : LipschitzWith (8 : NNReal) (aux_standardBumpFiniteDensity 3) := by
    apply lipschitzWith_of_nnnorm_deriv_le
    · intro z
      exact (aux_standardBumpFiniteDensity_succ_hasDerivAt 1 z).differentiableAt
    · intro z
      rw [← NNReal.coe_le_coe]
      change |deriv (aux_standardBumpFiniteDensity 3) z| ≤ (8 : ℝ)
      exact aux_standardBumpFiniteDensity_three_deriv_bound z
  have h := lipschitzWith_iff_norm_sub_le.mp hNN x y
  simpa only [Real.norm_eq_abs, NNReal.coe_ofNat] using h
end Auto
