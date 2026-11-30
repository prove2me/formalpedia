-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_two_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:10:41.823133+00:00
-- url     : https://prove2.me/submissions/870dca45-2312-4655-ab56-4fb0c94b71ee

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8d.hex_fa.Thm_Auto_aux_standardBumpFiniteDensity_succ_hasDerivAt
public import Theorems.hex_df.hex_78.Thm_Auto_aux_standardBumpFiniteDensity_two_deriv_bound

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
    |aux_standardBumpFiniteDensity 2 x - aux_standardBumpFiniteDensity 2 y| ≤
      8 * |x - y| := by
  have hNN : LipschitzWith (8 : NNReal) (aux_standardBumpFiniteDensity 2) := by
    apply lipschitzWith_of_nnnorm_deriv_le
    · intro z
      exact (aux_standardBumpFiniteDensity_succ_hasDerivAt 0 z).differentiableAt
    · intro z
      rw [← NNReal.coe_le_coe]
      change |deriv (aux_standardBumpFiniteDensity 2) z| ≤ (8 : ℝ)
      exact aux_standardBumpFiniteDensity_two_deriv_bound z
  have h := lipschitzWith_iff_norm_sub_le.mp hNN x y
  simpa only [Real.norm_eq_abs, NNReal.coe_ofNat] using h
end Auto
