-- Prove2me | solution 1 for homogeneousLevyTripletExponentScalesJumpMeasureV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:57:18.97843+00:00
-- url     : https://prove2.me/submissions/514d4770-4713-4c29-84e1-f524eeee73b4

import Theorems.hex_4b.hex_3e.Thm_ProbabilityTheory_LevyTriplet_eq_of_exponent_eq
import Theorems.hex_d9.hex_c1.Thm_positiveDilationPreservesRawLevyInputsV1
import Theorems.hex_dd.hex_b0.Thm_strictTruncationLevyJumpIntegralUnderPositiveSpatialDilationV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem rawLevyIntegrandEqV1 (z : ℝ) :
    levyIntegrand z = ENNReal.ofReal (min 1 (z^2)) := by
  unfold levyIntegrand
  by_cases h : z^2 ≤ 1
  · rw [min_eq_right (ENNReal.ofReal_le_one.mpr h),min_eq_right h]
  · have h' := le_of_not_ge h
    rw [min_eq_left (ENNReal.one_le_ofReal.mpr h'),min_eq_left h',ENNReal.ofReal_one]

theorem solution
    (η : LevyTriplet) (α : ℝ)
    (hK : ∀ θ, Integrable (levyExponentIntegrand θ) η.jumpMeasure)
    (hScale : ∀ r θ : ℝ, 0 < r →
      η.exponent (r*θ) = ((r^α:ℝ):ℂ)*η.exponent θ) :
    ∀ r : ℝ, 0 < r → Measure.map (fun z : ℝ => r*z) η.jumpMeasure =
      ENNReal.ofReal (r^α) • η.jumpMeasure := by
  intro r hr
  let ν := η.jumpMeasure
  let J (z : ℝ) := levyTruncation (r*z)-r*levyTruncation z
  let νR := ν.map (fun z : ℝ => r*z)
  let c := r^α
  have hc : 0 < c := Real.rpow_pos_of_pos hr _
  have hM : (∫⁻ z : ℝ, ENNReal.ofReal (min 1 (z^2)) ∂ν) < ⊤ := by
    simpa only [rawLevyIntegrandEqV1] using η.isLevyMeasure_jumpMeasure.2
  obtain ⟨hR0,hRM,hJ⟩ := positiveDilationPreservesRawLevyInputsV1
    ν η.isLevyMeasure_jumpMeasure.1 hM r hr
  have hGen : IsLevyMeasure νR :=
    ⟨hR0,by simpa only [rawLevyIntegrandEqV1] using hRM⟩
  have hMul : IsLevyMeasure (ENNReal.ofReal c • ν) := by
    refine ⟨?_,?_⟩
    · rw [Measure.smul_apply, show ν {0} = 0 from η.isLevyMeasure_jumpMeasure.1, smul_zero]
    · rw [lintegral_smul_measure]
      exact ENNReal.mul_lt_top (by simp) η.isLevyMeasure_jumpMeasure.2
  let R : LevyTriplet := ⟨r.toNNReal^2 * η.gaussianVariance,
    r*η.drift+(∫ z, J z ∂ν),νR,hGen⟩
  let T : LevyTriplet := ⟨c.toNNReal*η.gaussianVariance,c*η.drift,ENNReal.ofReal c • ν,hMul⟩
  let K (θ z : ℝ) := Complex.exp (Complex.I*(↑(θ*z):ℂ)) - 1 -
    Complex.I*(↑(θ*levyTruncation z):ℂ)
  have hKER (θ : ℝ) : levyExponentIntegrand θ = K θ := by
    funext z
    simp only [levyExponentIntegrand,K,mul_comm Complex.I]
  have hR (θ : ℝ) : R.exponent θ = η.exponent (r*θ) := by
    have hRT : (∫ z, K θ z ∂νR) = (∫ z, K (r*θ) z ∂ν) -
        Complex.I*(↑(θ*(∫ z, J z ∂ν)):ℂ) := by
      apply strictTruncationLevyJumpIntegralUnderPositiveSpatialDilationV1 ν r θ hJ
      change Integrable (K (r*θ)) ν
      rw [← hKER]
      exact hK (r*θ)
    simp only [LevyTriplet.exponent,R,hKER]
    rw [hRT]
    simp only [NNReal.coe_mul,NNReal.coe_pow,Real.coe_toNNReal _ hr.le]
    push_cast
    ring
  have hT (θ : ℝ) : T.exponent θ = (c:ℂ)*η.exponent θ := by
    simp only [LevyTriplet.exponent,T,NNReal.coe_mul,Real.coe_toNNReal _ hc.le]
    rw [integral_smul_measure,ENNReal.toReal_ofReal hc.le]
    simp [smul_eq_mul]
    push_cast
    ring
  have he : R.exponent = T.exponent := funext fun θ => by
    rw [hR,hT,hScale r θ hr]
  exact congrArg LevyTriplet.jumpMeasure (LevyTriplet.eq_of_exponent_eq he)
