-- Prove2me | solution 1 for CVQKD.Amplitude.field_radial_properties
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:48.829291+00:00
-- url     : https://prove2.me/submissions/a96daaa6-d745-4a96-a91f-11f8a220328e

import Definitions.hex_ef.hex_b6.Def_CVQKD_Amplitude_Fields
import Definitions.hex_b6.hex_b3.Def_CVQKD_Parallel_ClippingAssembly_Gentle
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt

noncomputable section

section
/-! Hilbert-vector fields, global radial correction and the unhalved
rank-one distance. No completeness of a trace-class subtype is used. -/

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped ComplexOrder
namespace CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC CVQKD.Parallel.ClippingAssembly
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace X] {μ : Measure X}

/-- Moving an exterior point of a ray onto the unit sphere cannot increase
its distance from any point of the closed unit ball. -/
private theorem unitBall_ray_sq (v e : H) (hv : ‖v‖ ≤ 1) (he : ‖e‖ = 1)
    (R : ℝ) (hR : 1 ≤ R) : ‖v - e‖ ^ 2 ≤ ‖v - R • e‖ ^ 2 := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have hi : inner ℝ v e ≤ 1 := by
    have h : inner ℝ v e ≤ ‖v‖ * ‖e‖ := re_inner_le_norm (𝕜 := ℝ) v e
    simpa only [he, mul_one] using h.trans (by simpa only [he, mul_one] using hv)
  have hR0 : 0 ≤ R := by linarith
  rw [norm_sub_sq (𝕜 := ℝ), norm_sub_sq (𝕜 := ℝ)]
  simp only [he, one_pow, norm_smul, Real.norm_of_nonneg hR0,
    mul_one, inner_smul_right, RCLike.re_to_real]
  nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ R + 1 - 2 * inner ℝ v e by linarith)]

/-- One global scalar, not pointwise normalization of the field. -/
private theorem radial_sq_distance_le (v w : H) (hv : ‖v‖ ≤ 1) :
    ‖v - (max 1 ‖w‖)⁻¹ • w‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by
  by_cases hw : ‖w‖ ≤ 1
  · simp only [max_eq_left hw, inv_one, one_smul, le_refl]
  have hpos : 0 < ‖w‖ := by linarith
  let e := ‖w‖⁻¹ • w
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hwe : ‖w‖ • e = w := by simp only [e, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  simpa only [max_eq_right (le_of_not_ge hw), hwe] using
    unitBall_ray_sq v e hv he ‖w‖ (le_of_not_ge hw)

/-- Exact scalar integral interpretation of the existing Hilbert L² norm. -/
private theorem toL2_norm_sq {f : X → H} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hf.toLp f))]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

private theorem fieldScale_eq {f : X → H} (hf : MemLp f 2 μ) :
    fieldScale f μ = (max 1 ‖hf.toLp f‖)⁻¹ := by
  rw [fieldScale, ← toL2_norm_sq hf, Real.sqrt_sq (norm_nonneg _)]
end CVQKD.Amplitude
end

/-! Hilbert-vector fields, global radial correction and the unhalved
rank-one distance. No completeness of a trace-class subtype is used. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped ComplexOrder
open CVQKD
open CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC CVQKD.Parallel.ClippingAssembly
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace X] {μ : Measure X}

theorem solution {v w : X → H} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (hvm : (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ 1) :
    (∫ x, ‖fieldScale w μ • w x‖ ^ 2 ∂μ) ≤ 1 ∧
    (∫ x, ‖v x - fieldScale w μ • w x‖ ^ 2 ∂μ) ≤
      ∫ x, ‖v x - w x‖ ^ 2 ∂μ := by
  have hvn : ‖hv.toLp v‖ ≤ 1 := by rw [← toL2_norm_sq hv] at hvm; nlinarith [norm_nonneg (hv.toLp v)]
  have hn := radial_norm_le_one (hw.toLp w)
  have hd := radial_sq_distance_le (hv.toLp v) (hw.toLp w) hvn
  rw [← fieldScale_eq hw] at hn hd
  constructor
  · change (∫ x, ‖(fieldScale w μ • w) x‖ ^ 2 ∂μ) ≤ 1
    rw [← toL2_norm_sq (hw.const_smul (fieldScale w μ)), MemLp.toLp_const_smul (fieldScale w μ) hw]
    nlinarith [norm_nonneg (fieldScale w μ • hw.toLp w)]
  · change (∫ x, ‖(v - fieldScale w μ • w) x‖ ^ 2 ∂μ) ≤ ∫ x, ‖(v - w) x‖ ^ 2 ∂μ
    rw [← toL2_norm_sq (hv.sub (hw.const_smul (fieldScale w μ))),
      ← toL2_norm_sq (hv.sub hw), MemLp.toLp_sub hv (hw.const_smul (fieldScale w μ)),
      MemLp.toLp_const_smul (fieldScale w μ) hw, MemLp.toLp_sub hv hw]
    exact hd
