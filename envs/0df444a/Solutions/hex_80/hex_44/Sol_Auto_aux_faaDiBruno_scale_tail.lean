-- Prove2me | solution 1 for Auto.aux_faaDiBruno_scale_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:51:45.068969+00:00
-- url     : https://prove2.me/submissions/99d223b9-7673-4327-87b4-5fb5b5c66050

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
theorem _root_.solution (N : ℕ) {t xi : ℝ}
    (ht : Real.sqrt 3 / 2 ≤ t) (hxi : 1 / 2 ≤ |xi|) :
    t ^ N * bracketBump (t * xi) ^ (N + 2) ≤
      (2 : ℝ) ^ (N + 1) * |xi|⁻¹ ^ 2 := by
  have htpos : 0 < t := by
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hxipos : 0 < |xi| := by linarith
  have htxpos : 0 < t * |xi| := mul_pos htpos hxipos
  have hbracket : bracketBump (t * xi) ≤ (t * |xi|)⁻¹ := by
    rw [bracketBump, abs_mul, abs_of_nonneg htpos.le]
    simpa only [one_div] using one_div_le_one_div_of_le htxpos (by linarith)
  have hbracketNonneg : 0 ≤ bracketBump (t * xi) := by
    rw [bracketBump]
    positivity
  have hpow : bracketBump (t * xi) ^ (N + 2) ≤ ((t * |xi|)⁻¹) ^ (N + 2) :=
    pow_le_pow_left₀ hbracketNonneg hbracket _
  have htSq : (3 : ℝ) / 4 ≤ t ^ 2 := by
    have hsqrtSq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc
      (3 : ℝ) / 4 = (Real.sqrt 3 / 2) ^ 2 := by
        rw [div_pow, hsqrtSq]
        norm_num
      _ ≤ t ^ 2 := (sq_le_sq₀ (by positivity) htpos.le).2 ht
  have htInvSq : t⁻¹ ^ 2 ≤ 2 := by
    calc
      t⁻¹ ^ 2 = (t ^ 2)⁻¹ := by rw [inv_pow]
      _ ≤ ((3 : ℝ) / 4)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 4) htSq
      _ ≤ 2 := by norm_num
  have hxiInv : |xi|⁻¹ ≤ 2 := by
    calc
      |xi|⁻¹ ≤ ((1 : ℝ) / 2)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hxi
      _ = 2 := by norm_num
  have hxiInvPow : |xi|⁻¹ ^ N ≤ (2 : ℝ) ^ N :=
    pow_le_pow_left₀ (inv_nonneg.mpr hxipos.le) hxiInv _
  calc
    t ^ N * bracketBump (t * xi) ^ (N + 2) ≤
        t ^ N * ((t * |xi|)⁻¹) ^ (N + 2) :=
      mul_le_mul_of_nonneg_left hpow (pow_nonneg htpos.le _)
    _ = t⁻¹ ^ 2 * (|xi|⁻¹ ^ N * |xi|⁻¹ ^ 2) := by
      rw [mul_inv_rev, pow_add, mul_pow, mul_pow]
      have htn : t ^ N * t⁻¹ ^ N = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt htpos), one_pow]
      rw [show t ^ N * (|xi|⁻¹ ^ N * t⁻¹ ^ N * (|xi|⁻¹ ^ 2 * t⁻¹ ^ 2)) =
          (t ^ N * t⁻¹ ^ N) * t⁻¹ ^ 2 * (|xi|⁻¹ ^ N * |xi|⁻¹ ^ 2) by ring, htn]
      ring
    _ ≤ 2 * ((2 : ℝ) ^ N * |xi|⁻¹ ^ 2) := by
      apply mul_le_mul htInvSq
      · apply mul_le_mul_of_nonneg_right hxiInvPow
        exact pow_nonneg (inv_nonneg.mpr hxipos.le) _
      · exact mul_nonneg (pow_nonneg (by positivity) _)
          (pow_nonneg (inv_nonneg.mpr hxipos.le) _)
      · norm_num
    _ = (2 : ℝ) ^ (N + 1) * |xi|⁻¹ ^ 2 := by
      rw [pow_succ]
      ring
end Auto
