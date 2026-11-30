-- Prove2me | solution 1 for Auto.aux_phiJ_sqrt_comp_second_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:24:47.032113+00:00
-- url     : https://prove2.me/submissions/146201f6-85bf-4ee2-a2d9-08f1029fd241

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h0 : ∀ x, 1 ≤ f x) (h1 : ∀ x, |deriv f x| ≤ 1)
    (h2 : ∀ x, |iteratedDeriv 2 f x| ≤ 1) (x : ℝ) :
    |iteratedDeriv 2 (fun y => √(f y)) x| ≤ 1 := by
  have hfx : 0 < f x := lt_of_lt_of_le zero_lt_one (h0 x)
  have hsqrt : 1 ≤ √(f x) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (h0 x)
  have hcomp : ContDiffAt ℝ 2 (√·) (f x) := Real.contDiffAt_sqrt hfx.ne'
  rw [show (fun y => √(f y)) = (√·) ∘ f by rfl,
    iteratedDeriv_comp_two hcomp hf.contDiffAt]
  have htwo : iteratedDeriv 2 (√·) (f x) = -(1 / (4 * f x * √(f x))) := by
    have htwo' : iteratedDeriv 2 (√·) = deriv (deriv (√·)) := by
      simpa only [iteratedDeriv_one] using
        (iteratedDeriv_succ (n := 1) (f := (√·)))
    rw [htwo']
    have hloc : deriv (√·) =ᶠ[nhds (f x)] fun z : ℝ => 1 / (2 * √z) := by
      filter_upwards [eventually_gt_nhds hfx] with z hz
      exact (Real.hasDerivAt_sqrt hz.ne').deriv
    rw [hloc.deriv_eq]
    rw [deriv_const_div 1 (by
      exact (Real.hasDerivAt_sqrt hfx.ne').differentiableAt.const_mul 2) (by positivity)]
    rw [deriv_const_mul_field, (Real.hasDerivAt_sqrt hfx.ne').deriv]
    have hsq : (√(f x)) ^ 2 = f x := Real.sq_sqrt hfx.le
    field_simp [Real.sqrt_ne_zero'.mpr hfx]
    nlinarith
  rw [htwo, (Real.hasDerivAt_sqrt hfx.ne').deriv]
  calc
    |-(1 / (4 * f x * √(f x))) * deriv f x ^ 2 +
        (1 / (2 * √(f x))) * iteratedDeriv 2 f x| ≤
        |-(1 / (4 * f x * √(f x))) * deriv f x ^ 2| +
          |(1 / (2 * √(f x))) * iteratedDeriv 2 f x| := abs_add_le _ _
    _ ≤ (1 / 4 : ℝ) + 1 / 2 := by
      gcongr
      · rw [abs_mul, abs_neg, abs_div, abs_one]
        have hden : 0 < 4 * f x * √(f x) := by positivity
        rw [abs_of_pos hden]
        have hdenle : 4 ≤ 4 * f x * √(f x) := by nlinarith [h0 x, hsqrt]
        have hinv : (4 * f x * √(f x))⁻¹ ≤ (4 : ℝ)⁻¹ :=
          (inv_le_inv₀ hden (by norm_num)).mpr hdenle
        calc
          (1 / (4 * f x * √(f x))) * |deriv f x ^ 2| ≤
              (1 / (4 * f x * √(f x))) * 1 := by
                gcongr
                rw [abs_pow]
                simpa using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (h1 x)
          _ = (4 * f x * √(f x))⁻¹ := by ring
          _ ≤ (4 : ℝ)⁻¹ := hinv
          _ = 1 / 4 := by norm_num
      · rw [abs_mul, abs_div, abs_one]
        have hden : 0 < 2 * √(f x) := by positivity
        rw [abs_of_pos hden]
        have hdenle : 2 ≤ 2 * √(f x) := by nlinarith [hsqrt]
        have hinv : (2 * √(f x))⁻¹ ≤ (2 : ℝ)⁻¹ :=
          (inv_le_inv₀ hden (by norm_num)).mpr hdenle
        calc
          (1 / (2 * √(f x))) * |iteratedDeriv 2 f x| ≤
              (1 / (2 * √(f x))) * 1 := by gcongr; exact h2 x
          _ = (2 * √(f x))⁻¹ := by ring
          _ ≤ (2 : ℝ)⁻¹ := hinv
          _ = 1 / 2 := by norm_num
    _ ≤ 1 := by norm_num
end Auto
