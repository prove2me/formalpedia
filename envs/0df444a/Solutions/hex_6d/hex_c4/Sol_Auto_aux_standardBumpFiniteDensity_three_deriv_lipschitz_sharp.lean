-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_three_deriv_lipschitz_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:13:16.698298+00:00
-- url     : https://prove2.me/submissions/9a5326ab-5d89-4417-859a-d67a1b13ce44

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_7a.hex_0f.Thm_Auto_aux_standardBumpFiniteDensity_three_second_hasDerivAt
public import Theorems.hex_d0.hex_6b.Thm_Auto_aux_standardBumpFiniteDensity_three_second_deriv_bound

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
    |deriv (aux_standardBumpFiniteDensity 3) x -
      deriv (aux_standardBumpFiniteDensity 3) y| ≤ 128 * |x - y| := by
  have hNN : LipschitzWith (128 : NNReal) (deriv (aux_standardBumpFiniteDensity 3)) := by
    apply lipschitzWith_of_nnnorm_deriv_le
    · intro z
      exact (aux_standardBumpFiniteDensity_three_second_hasDerivAt z).differentiableAt
    · intro z
      rw [← NNReal.coe_le_coe]
      change |deriv (deriv (aux_standardBumpFiniteDensity 3)) z| ≤ (128 : ℝ)
      exact aux_standardBumpFiniteDensity_three_second_deriv_bound z
  have h := lipschitzWith_iff_norm_sub_le.mp hNN x y
  simpa only [Real.norm_eq_abs, NNReal.coe_ofNat] using h
end Auto
