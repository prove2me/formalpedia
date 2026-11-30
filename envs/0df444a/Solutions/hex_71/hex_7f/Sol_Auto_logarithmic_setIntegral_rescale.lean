-- Prove2me | solution 1 for Auto.logarithmic_setIntegral_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:20.19986+00:00
-- url     : https://prove2.me/submissions/7565c930-9861-4bea-ba9e-66fda9a242c6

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
theorem _root_.solution (a : ℝ) (ha : 0 < a)
    (g : ℝ → ℝ) :
    (∫ t : ℝ in Set.Icc a (a * 2), |g t| ^ 2 * t⁻¹) =
      ∫ t : ℝ in Set.Icc 1 2, |g (a * t)| ^ 2 * t⁻¹ := by
  let h : ℝ → ℝ := fun u => |g u| ^ 2 * u⁻¹
  have hinterval :
      (∫ t : ℝ in Set.Icc a (a * 2), h t) =
        a * ∫ t : ℝ in Set.Icc 1 2, h (a * t) := by
    have hcomp := intervalIntegral.integral_comp_mul_left h ha.ne'
      (a := (1 : ℝ)) (b := 2)
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by nlinarith)]
    calc
      (∫ t : ℝ in a..a * 2, h t) = a * (a⁻¹ * ∫ t : ℝ in a..a * 2, h t) := by
        field_simp [ha.ne']
      _ = a * ∫ t : ℝ in 1..2, h (a * t) := by
        rw [hcomp]
        simp only [smul_eq_mul]
        ring_nf
      _ = a * ∫ t : ℝ in Set.Icc 1 2, h (a * t) := by
        congr 1
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num)]
  change (∫ t : ℝ in Set.Icc a (a * 2), h t) = _
  rw [hinterval]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  dsimp [h]
  field_simp [ha.ne']
end Auto
