-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.scratch_caseTwo_orthogonal_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:49.747061+00:00
-- url     : https://prove2.me/submissions/fb290499-36ea-4c8c-8f73-8d8f9796fc0b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution (x y : ℝ) :
    |x| ≤ 3 * |(-x + y) / Real.sqrt 2| ∨
      |(x + y) / Real.sqrt 2| ≤ 3 * |y| := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_sq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := by norm_num
  have hsqrt_le : Real.sqrt (2 : ℝ) ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  let a : ℝ := (x + y) / Real.sqrt 2
  let b : ℝ := (-x + y) / Real.sqrt 2
  have hx : x = y - Real.sqrt 2 * b := by
    dsimp [b]
    field_simp [ne_of_gt hsqrt]
    ring
  have ha : a = Real.sqrt 2 * y - b := by
    dsimp [a, b]
    field_simp [ne_of_gt hsqrt]
    rw [hsqrt_sq]
    ring
  by_cases hleft : |x| ≤ 3 * |b|
  · exact Or.inl (by simpa [b] using hleft)
  · right
    have hleft' : 3 * |b| < |x| := lt_of_not_ge hleft
    have hboundx : |x| ≤ |y| + Real.sqrt 2 * |b| := by
      rw [hx]
      calc
        |y - Real.sqrt 2 * b| ≤ |y| + |Real.sqrt 2 * b| := by
          simpa using (abs_sub_le y 0 (Real.sqrt 2 * b))
        _ = |y| + Real.sqrt 2 * |b| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsqrtb : Real.sqrt 2 * |b| ≤ (3 / 2 : ℝ) * |b| :=
      mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg _)
    have hbsmall : (3 / 2 : ℝ) * |b| < |y| := by
      nlinarith [hboundx, hsqrtb]
    have habound : |a| ≤ Real.sqrt 2 * |y| + |b| := by
      rw [ha]
      calc
        |Real.sqrt 2 * y - b| ≤ |Real.sqrt 2 * y| + |b| := by
          simpa using (abs_sub_le (Real.sqrt 2 * y) 0 b)
        _ = Real.sqrt 2 * |y| + |b| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsqrty : Real.sqrt 2 * |y| ≤ (3 / 2 : ℝ) * |y| :=
      mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg _)
    have hbsmall' : |b| ≤ (2 / 3 : ℝ) * |y| := by
      nlinarith [hbsmall]
    have hfinal : |a| ≤ 3 * |y| := by
      nlinarith [habound, hsqrty, hbsmall']
    simpa [a] using hfinal
end Auto.aux_caseTwo.ScratchCase2Fourier
