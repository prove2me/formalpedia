-- Prove2me | solution 1 for Auto.thetaTOffcenter_two_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:05:39.935446+00:00
-- url     : https://prove2.me/submissions/6addf15f-4e1a-4282-a083-b78056e7504f

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_34.hex_be.Thm_Auto_thetaTOffcenter_bracket_pos
public import Theorems.hex_42.hex_db.Thm_Auto_thetaTOffcenter_bracket_sq_le_three_halves
public import Theorems.hex_9a.hex_89.Thm_Auto_thetaTOffcenter_mass
public import Theorems.hex_f1.hex_1e.Thm_Auto_thetaTOffcenter_integrable_shift
public import Theorems.hex_ed.hex_6c.Thm_Auto_thetaTOffcenter_scale
public import Theorems.hex_77.hex_83.Thm_Auto_thetaTOffcenter_combine
public import Theorems.hex_9e.hex_5a.Thm_Auto_thetaTOffcenter_rpow_thirteen_halves
public import Theorems.hex_1e.hex_3e.Thm_Auto_thetaTOffcenter_two_point

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (R v₀ v₁ : ℝ) (hR : 0 < R) (hRtwo : 2 ≤ R)
    (h₀ : ¬ 3 * R ≤ |v₀|) (h₁ : ¬ 3 * R ≤ |v₁|) :
    Real.rpow R (-(1 / 2 : ℝ)) *
        ∫ t : ℝ in Set.Icc 1 2,
          bracketBump (v₀ - t * R) ^ 2 * bracketBump (v₁ - t * R) ^ 2 ≤
      133 * (Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ) *
        Real.rpow (bracketBump (v₀ - v₁)) (3 / 2 : ℝ)) := by
  have h₀small : |v₀| < 3 * R := lt_of_not_ge h₀
  have h₁small : |v₁| < 3 * R := lt_of_not_ge h₁
  have hsum : 1 + |v₀ + v₁| ≤ (13 / 2 : ℝ) * R := by
    nlinarith [abs_add_le v₀ v₁]
  have hscale : Real.rpow R (-(3 / 2 : ℝ)) ≤
      Real.rpow (13 / 2 : ℝ) (3 / 2 : ℝ) *
        Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ) :=
    thetaTOffcenter_scale R (13 / 2 : ℝ) (v₀ + v₁) hR (by norm_num) hsum
  have hpoint (t : ℝ) :
      bracketBump (v₀ - t * R) ^ 2 * bracketBump (v₁ - t * R) ^ 2 ≤
        2 * bracketBump (v₀ - v₁) ^ 2 *
          (bracketBump (v₀ - t * R) ^ 2 + bracketBump (v₁ - t * R) ^ 2) := by
    have h := thetaTOffcenter_two_point (v₀ - t * R) (v₁ - t * R)
    convert h using 1; ring_nf
  have hI₀ : Integrable (fun t : ℝ ↦ bracketBump (v₀ - t * R) ^ 2) :=
    thetaTOffcenter_integrable_shift R v₀ hR
  have hI₁ : Integrable (fun t : ℝ ↦ bracketBump (v₁ - t * R) ^ 2) :=
    thetaTOffcenter_integrable_shift R v₁ hR
  have hint : ∫ t : ℝ in Set.Icc 1 2,
      bracketBump (v₀ - t * R) ^ 2 * bracketBump (v₁ - t * R) ^ 2 ≤
      8 * bracketBump (v₀ - v₁) ^ 2 * R⁻¹ := by
    calc
      ∫ t : ℝ in Set.Icc 1 2,
          bracketBump (v₀ - t * R) ^ 2 * bracketBump (v₁ - t * R) ^ 2 ≤
          ∫ t : ℝ in Set.Icc 1 2,
            2 * bracketBump (v₀ - v₁) ^ 2 *
              (bracketBump (v₀ - t * R) ^ 2 + bracketBump (v₁ - t * R) ^ 2) := by
        apply MeasureTheory.setIntegral_mono_of_nonneg
        · exact fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
        · exact fun t _ ↦ hpoint t
        · exact (((hI₀.add hI₁).const_mul _).integrableOn)
      _ = (2 * bracketBump (v₀ - v₁) ^ 2) *
          ((∫ t : ℝ in Set.Icc 1 2, bracketBump (v₀ - t * R) ^ 2) +
            (∫ t : ℝ in Set.Icc 1 2, bracketBump (v₁ - t * R) ^ 2)) := by
        rw [integral_const_mul, integral_add hI₀.integrableOn hI₁.integrableOn]
      _ ≤ (2 * bracketBump (v₀ - v₁) ^ 2) * (2 * R⁻¹ + 2 * R⁻¹) := by
        apply mul_le_mul_of_nonneg_left
        · exact add_le_add (thetaTOffcenter_mass R v₀ hR) (thetaTOffcenter_mass R v₁ hR)
        · exact mul_nonneg (by norm_num) (sq_nonneg _)
      _ = 8 * bracketBump (v₀ - v₁) ^ 2 * R⁻¹ := by ring
  calc
    Real.rpow R (-(1 / 2 : ℝ)) *
        ∫ t : ℝ in Set.Icc 1 2,
          bracketBump (v₀ - t * R) ^ 2 * bracketBump (v₁ - t * R) ^ 2 ≤
        Real.rpow R (-(1 / 2 : ℝ)) *
          (8 * bracketBump (v₀ - v₁) ^ 2 * R⁻¹) := by
      exact mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg hR.le _)
    _ = (8 * bracketBump (v₀ - v₁) ^ 2) *
        (Real.rpow R (-(1 / 2 : ℝ)) * R⁻¹) := by ring
    _ = (8 * bracketBump (v₀ - v₁) ^ 2) *
        Real.rpow R (-(3 / 2 : ℝ)) := by rw [thetaTOffcenter_combine R hR]
    _ ≤ (8 * bracketBump (v₀ - v₁) ^ 2) *
        (Real.rpow (13 / 2 : ℝ) (3 / 2 : ℝ) *
          Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hscale (mul_nonneg (by norm_num) (sq_nonneg _))
    _ ≤ (8 * Real.rpow (13 / 2 : ℝ) (3 / 2 : ℝ)) *
        (Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ) *
          Real.rpow (bracketBump (v₀ - v₁)) (3 / 2 : ℝ)) := by
      have hsq := thetaTOffcenter_bracket_sq_le_three_halves (v₀ - v₁)
      calc
        8 * bracketBump (v₀ - v₁) ^ 2 *
            (Real.rpow (13 / 2 : ℝ) (3 / 2 : ℝ) *
              Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ)) =
            (8 * Real.rpow (13 / 2 : ℝ) (3 / 2 : ℝ) *
              Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ)) *
                bracketBump (v₀ - v₁) ^ 2 := by ring
        _ ≤ (8 * Real.rpow (13 / 2 : ℝ) (3 / 2 : ℝ) *
              Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ)) *
                Real.rpow (bracketBump (v₀ - v₁)) (3 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left hsq
          exact mul_nonneg
            (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
            (Real.rpow_nonneg (thetaTOffcenter_bracket_pos (v₀ + v₁)).le _)
        _ = 8 * Real.rpow (13 / 2 : ℝ) (3 / 2 : ℝ) *
            (Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ) *
              Real.rpow (bracketBump (v₀ - v₁)) (3 / 2 : ℝ)) := by ring
    _ ≤ 133 * (Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ) *
          Real.rpow (bracketBump (v₀ - v₁)) (3 / 2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right
      · nlinarith [thetaTOffcenter_rpow_thirteen_halves]
      · exact mul_nonneg (Real.rpow_nonneg (thetaTOffcenter_bracket_pos (v₀ + v₁)).le _)
          (Real.rpow_nonneg (thetaTOffcenter_bracket_pos (v₀ - v₁)).le _)
end Auto
