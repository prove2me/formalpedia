-- Prove2me | solution 1 for Auto.aux_sinc_standard_factor_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:15:19.112131+00:00
-- url     : https://prove2.me/submissions/ccd23b16-8bf7-405c-916e-801a9b5c0877

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_28.hex_40.Thm_Auto_aux_sinc_sub_one_sq_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (R : ℝ) (hR : 0 ≤ R) (i : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-R) R) :
    |Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) - 1| ≤
      ((Real.pi / 4) * R) ^ 2 * ((1 / 4 : ℝ) ^ i) := by
  have habsx : |x| ≤ R := abs_le.mpr hx
  have hxsq : x ^ 2 ≤ R ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg x) hR).mpr habsx
    simpa only [sq_abs] using h
  have hinvpow : (((2 : ℝ)⁻¹) ^ i) ^ 2 = (1 / 4 : ℝ) ^ i := by
    rw [← pow_mul, show i * 2 = 2 * i by omega, pow_mul]
    norm_num
  calc
    |Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) - 1| ≤
        ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) ^ 2 :=
      aux_sinc_sub_one_sq_bound _
    _ = ((Real.pi / 4) ^ 2 * x ^ 2) * ((1 / 4 : ℝ) ^ i) := by
      rw [mul_pow, mul_pow, hinvpow]
    _ ≤ ((Real.pi / 4) ^ 2 * R ^ 2) * ((1 / 4 : ℝ) ^ i) := by
      gcongr
    _ = ((Real.pi / 4) * R) ^ 2 * ((1 / 4 : ℝ) ^ i) := by ring
end Auto
