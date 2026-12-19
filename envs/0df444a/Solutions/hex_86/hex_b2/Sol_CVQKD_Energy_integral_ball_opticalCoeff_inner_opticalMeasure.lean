-- Prove2me | solution 1 for CVQKD.Energy.integral_ball_opticalCoeff_inner_opticalMeasure
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:16:33.113893+00:00
-- url     : https://prove2.me/submissions/c47c6b42-dd48-4232-ba69-7aebac85f9f2

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_68.hex_3a.Def_CVQKD_Energy_OpticalMoments
import Definitions.hex_bf.hex_d8.Def_CVQKD_Energy_RadialBall
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_1d.hex_6c.Def_CVQKD_Heterodyne_CoefficientMoments
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Theorems.hex_47.hex_b9.Thm_CVQKD_Energy_integral_homogeneous_radial
import Theorems.hex_26.hex_3e.Thm_CVQKD_Energy_measurableSet_amplitudeBall
import Theorems.hex_a3.hex_af.Thm_CVQKD_Energy_opticalCoeff_pair_integral_polar
import Theorems.hex_70.hex_b6.Thm_CVQKD_Energy_opticalCoeff_pair_radial
import Theorems.hex_63.hex_46.Thm_CVQKD_Energy_radialBallIntegral_eq_tail
import Theorems.hex_29.hex_d6.Thm_CVQKD_Energy_radialGaussianMoment_diagonal
import Theorems.hex_67.hex_b8.Thm_CVQKD_Energy_radialGaussianMoment_pos

noncomputable section

section
/-! Actual optical ball matrix elements, including every off-diagonal.
The sphere factor is determined from the existing full optical moments,
never imposed as a spectral property of an abstract effect. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory Set Metric
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne
variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]

omit [DecidableEq M] in
private theorem opticalCoeff_pair_ball_polar (d e : Occupation M) (R : ℝ) :
    (∫ α : Amplitudes M in amplitudeBall M R, conj (opticalCoeff α d) * opticalCoeff α e) =
      (radialBallIntegral (Fintype.card M) (d.degree + e.degree) R : ℂ) *
        angularCoeffMoment d e := by
  let g := fun α : Amplitudes M => conj (exponentialCoeff α d) * exponentialCoeff α e
  let w := fun r : ℝ => ((if r ^ 2 ≤ R then Real.exp (-r ^ 2) else 0 : ℝ) : ℂ)
  have he : (amplitudeBall M R).indicator
      (fun α => conj (opticalCoeff α d) * opticalCoeff α e) = fun α => w ‖α‖ * g α := by
    funext α
    by_cases h : ‖α‖ ^ 2 ≤ R
    · simp only [Set.indicator, amplitudeBall, mem_ofPred_eq, h, if_true, w, g,
        opticalCoeff_pair_radial]
    · simp only [Set.indicator, amplitudeBall, mem_ofPred_eq, h, if_false, w,
        Complex.ofReal_zero, zero_mul]
  have hi : Integrable (fun α => w ‖α‖ * g α) volume := by
    rw [← he]
    exact (integrable_opticalCoeff_inner d e).indicator (measurableSet_amplitudeBall R)
  rw [← integral_indicator (measurableSet_amplitudeBall R), he,
    integral_homogeneous_radial volume g w (d.degree + e.degree)
      (fun r _ α => exponentialCoeff_pair_homogeneous r α d e) hi,
    amplitude_real_finrank]
  congr 1
  simp only [w, Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal,
    radialBallIntegral]

/-- Exact optical ball coefficient moments for all occupation pairs. -/
private theorem integral_ball_opticalCoeff_inner (d e : Occupation M) (R : ℝ) :
    (∫ α : Amplitudes M in amplitudeBall M R, conj (opticalCoeff α d) * opticalCoeff α e) =
      if d = e then
        (photonBallTail (Fintype.card M) d.degree R : ℂ) * (Real.pi : ℂ) ^ Fintype.card M
      else 0 := by
  have hf := opticalCoeff_pair_integral_polar d e
  rw [integral_opticalCoeff_inner] at hf
  rw [opticalCoeff_pair_ball_polar]
  by_cases hde : d = e
  · subst e
    rw [if_pos rfl] at hf ⊢
    have hn : d.degree + d.degree = 2 * d.degree := by omega
    rw [hn, radialGaussianMoment_diagonal (Fintype.card_pos_iff.mpr inferInstance)] at hf
    rw [hn, radialBallIntegral_eq_tail (Fintype.card_pos_iff.mpr inferInstance)]
    calc
      _ = (photonBallTail (Fintype.card M) d.degree R : ℂ) *
          (((1 / 2 : ℝ) * ((Fintype.card M + d.degree - 1).factorial : ℝ) : ℝ) : ℂ) *
            angularCoeffMoment d d := by push_cast; ring
      _ = _ := by rw [mul_assoc, ← hf]
  · rw [if_neg hde] at hf ⊢
    have hz : angularCoeffMoment d e = 0 :=
      (mul_eq_zero.mp hf.symm).resolve_left
        (Complex.ofReal_ne_zero.mpr (radialGaussianMoment_pos _ _).ne')
    rw [hz, mul_zero]
end CVQKD.Energy
end

/-! Actual optical ball matrix elements, including every off-diagonal.
The sphere factor is determined from the existing full optical moments,
never imposed as a spectral property of an abstract effect. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory Set Metric
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne
variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]

theorem solution (d e : Occupation M) (R : ℝ) :
    (∫ α in amplitudeBall M R, conj (opticalCoeff α d) * opticalCoeff α e ∂opticalMeasure M) =
      if d = e then (photonBallTail (Fintype.card M) d.degree R : ℂ) else 0 := by
  rw [opticalMeasure, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), integral_ball_opticalCoeff_inner]
  by_cases h : d = e
  · simp only [if_pos h, Complex.real_smul]
    push_cast
    have hp : (Real.pi : ℂ) ^ Fintype.card M ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp
  · simp only [if_neg h, smul_zero]
