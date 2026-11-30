-- Prove2me | solution 1 for Auto.aux_standardBump_base_abs_le_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:49:09.932078+00:00
-- url     : https://prove2.me/submissions/ce098a4f-05fd-4111-b167-1928f08aef09

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d6.hex_0e.Thm_Auto_aux_standardBump_base_sinc_abs_le_majorant

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    |aux_intervalIndicatorFourier (3 / 4) x| ≤ 3 := by
  calc
    |aux_intervalIndicatorFourier (3 / 4) x| ≤ 3 * (1 + |x|)⁻¹ :=
      aux_standardBump_base_sinc_abs_le_majorant x
    _ ≤ 3 * 1 := by
      gcongr
      exact (inv_le_one₀ (by positivity)).2 (by linarith [abs_nonneg x])
    _ = 3 := by ring
end Auto
