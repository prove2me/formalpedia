-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_pair_logIntegral_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:38:34.68828+00:00
-- url     : https://prove2.me/submissions/f0567ab2-bc8e-40ec-87e6-e92e13bc2ed6

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_0b.hex_f3.Thm_Auto_aux_leftBumpOneShort_pair_contDiff
public import Theorems.hex_06.hex_36.Thm_Auto_aux_leftBumpOneShort_integral_comp_inv_hasDeriv
public import Theorems.hex_41.hex_29.Thm_Auto_aux_leftBumpOneShort_integral_comp_hasDeriv
public import Theorems.hex_1b.hex_dd.Thm_Auto_aux_leftBumpOneShort_norm_setIntegral_Icc_le_const

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (q : ℝ → ℂ) (hq : ContDiff ℝ 2 q) (C : ℝ) (hC : 0 ≤ C)
    (hqbound : ∀ m : ℕ, m ≤ 2 → ∀ x : ℝ,
      ‖iteratedDeriv m q x‖ ≤ C) :
    ∀ m : ℕ, m < 3 → ∀ x : ℝ,
      ‖iteratedDeriv m (fun z : ℝ =>
        ∫ t : ℝ in Icc (1 : ℝ) 2,
          q (t * z) * q (-(t * z)) * ((t⁻¹ : ℝ) : ℂ)) x‖ ≤ 8 * C ^ 2 := by
  let H : ℝ → ℂ := fun z => q z * q (-z)
  have hH : ContDiff ℝ 2 H := by
    dsimp [H]
    exact aux_leftBumpOneShort_pair_contDiff q hq
  have hHbound : ∀ m : ℕ, m ≤ 2 → ∀ x : ℝ,
      ‖iteratedDeriv m H x‖ ≤ (2 : ℝ) ^ m * C ^ 2 := by
    intro m hm x
    dsimp [H]
    exact aux_leftBumpOneShort_pair_deriv_bound q hq C hC hqbound m hm x
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  have hH0 : ∀ x : ℝ, ‖H x‖ ≤ C ^ 2 := by
    intro x
    simpa only [iteratedDeriv_zero, pow_zero, one_mul] using hHbound 0 (by norm_num) x
  have hH1 : ∀ x : ℝ, ‖deriv H x‖ ≤ 2 * C ^ 2 := by
    intro x
    rw [← iteratedDeriv_one]
    simpa using hHbound 1 (by norm_num) x
  have hH2 : ∀ x : ℝ, ‖deriv (deriv H) x‖ ≤ 4 * C ^ 2 := by
    intro x
    have heq : iteratedDeriv 2 H = deriv (deriv H) := by
      rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
    rw [← heq]
    convert hHbound 2 (by norm_num) x using 1; norm_num
  have hHtwo : ContDiff ℝ 2 H := hH
  have hHderiv : ContDiff ℝ 1 (deriv H) := by simpa using hH.deriv'
  let I0 : ℝ → ℂ := fun z => ∫ t : ℝ in Icc (1 : ℝ) 2,
    H (t * z) * ((t⁻¹ : ℝ) : ℂ)
  let I1 : ℝ → ℂ := fun z => ∫ t : ℝ in Icc (1 : ℝ) 2, deriv H (t * z)
  let I2 : ℝ → ℂ := fun z => ∫ t : ℝ in Icc (1 : ℝ) 2,
    (t : ℝ) • deriv (deriv H) (t * z)
  have hD1 : ∀ x : ℝ, HasDerivAt I0 (I1 x) x := by
    intro x
    simpa only [I0, I1] using
      aux_leftBumpOneShort_integral_comp_inv_hasDeriv H hHtwo (2 * C ^ 2) hH1 x
  have hD2 : ∀ x : ℝ, HasDerivAt I1 (I2 x) x := by
    intro x
    simpa only [I1, I2] using
      aux_leftBumpOneShort_integral_comp_hasDeriv (deriv H) hHderiv (4 * C ^ 2)
        (by positivity) hH2 x
  have hI1 : deriv I0 = I1 := by
    funext x
    exact (hD1 x).deriv
  have hI2 : deriv I1 = I2 := by
    funext x
    exact (hD2 x).deriv
  have hI0bound : ∀ x : ℝ, ‖I0 x‖ ≤ C ^ 2 := by
    intro x
    apply aux_leftBumpOneShort_norm_setIntegral_Icc_le_const
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (le_trans zero_lt_one.le ht.1))]
    have htinvle : t⁻¹ ≤ 1 :=
      (inv_le_one₀ (lt_of_lt_of_le zero_lt_one ht.1)).2 ht.1
    calc
      ‖H (t * x)‖ * t⁻¹ ≤ C ^ 2 * t⁻¹ :=
        mul_le_mul_of_nonneg_right (hH0 _) (inv_nonneg.mpr (le_trans zero_lt_one.le ht.1))
      _ ≤ C ^ 2 * 1 := mul_le_mul_of_nonneg_left htinvle hC2
      _ = C ^ 2 := by ring
  have hI1bound : ∀ x : ℝ, ‖I1 x‖ ≤ 2 * C ^ 2 := by
    intro x
    apply aux_leftBumpOneShort_norm_setIntegral_Icc_le_const
    intro t ht
    exact hH1 _
  have hI2bound : ∀ x : ℝ, ‖I2 x‖ ≤ 8 * C ^ 2 := by
    intro x
    apply aux_leftBumpOneShort_norm_setIntegral_Icc_le_const
    intro t ht
    dsimp [I2]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_trans zero_lt_one.le ht.1)]
    calc
      t * ‖deriv (deriv H) (t * x)‖ ≤ t * (4 * C ^ 2) :=
        mul_le_mul_of_nonneg_left (hH2 _) (le_trans zero_lt_one.le ht.1)
      _ ≤ 2 * (4 * C ^ 2) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
      _ = 8 * C ^ 2 := by ring
  intro m hm x
  interval_cases m
  · rw [iteratedDeriv_zero]
    change ‖I0 x‖ ≤ _
    exact (hI0bound x).trans (by nlinarith [sq_nonneg C])
  · rw [iteratedDeriv_one, hI1]
    exact (hI1bound x).trans (by nlinarith [sq_nonneg C])
  · rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ,
      iteratedDeriv_one, hI1, hI2]
    exact hI2bound x
end Auto
