-- Prove2me | solution 1 for NullConeGravity.jt_clock_dilation_readout
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T03:51:34.826855+00:00
-- url     : https://prove2.me/submissions/01488fc4-8445-47b8-ac08-7b26b20c95c0

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open Complex MeasureTheory
open scoped Interval ComplexConjugate

theorem solution (ℓ : ℝ) (h : ℝ → ℂ) (smooth : ContDiff ℝ 1 h) (ℏ : ℝ) (n : ℤ) :
    let F := fun x => ∫ u in (0 : ℝ)..x, ‖h u‖ ^ 2
    let k : ℂ := (2 * Real.pi * (n : ℝ) : ℝ)
    let ψ := fun x => h x * Complex.exp (k * (F x : ℂ) * Complex.I)
    let D := fun (f : ℝ → ℂ) (x : ℝ) =>
      -(Complex.I * (ℏ : ℂ)) * ((x : ℂ) * deriv f x + (1 / 2 : ℂ) * f x)
    (∫ x in (0 : ℝ)..ℓ, conj (ψ x) * D ψ x) - (∫ x in (0 : ℝ)..ℓ, conj (h x) * D h x) =
      k * (ℏ : ℂ) * ((∫ x in (0 : ℝ)..ℓ, x * ‖h x‖ ^ 4 : ℝ) : ℂ) := by
  let F := fun x => ∫ u in (0 : ℝ)..x, ‖h u‖ ^ 2
  let k : ℂ := (2 * Real.pi * (n : ℝ) : ℝ)
  let phase := fun x => Complex.exp (k * (F x : ℂ) * Complex.I)
  let ψ := fun x => h x * phase x
  let D := fun (f : ℝ → ℂ) (x : ℝ) =>
    -(Complex.I * (ℏ : ℂ)) * ((x : ℂ) * deriv f x + (1 / 2 : ℂ) * f x)
  change (∫ x in (0 : ℝ)..ℓ, conj (ψ x) * D ψ x) -
      (∫ x in (0 : ℝ)..ℓ, conj (h x) * D h x) = _
  have ch : Continuous h := smooth.continuous
  have ch' : Continuous (deriv h) := smooth.continuous_deriv le_rfl
  have cdensity : Continuous (fun x => ‖h x‖ ^ 2) := ch.norm.pow 2
  have cF : Continuous F := (intervalIntegral.differentiable_integral_of_continuous cdensity).continuous
  have cphase : Continuous phase := by unfold phase; fun_prop
  have dF (x : ℝ) : HasDerivAt F (‖h x‖ ^ 2) x :=
    intervalIntegral.integral_hasDerivAt_right (cdensity.intervalIntegrable _ _)
      cdensity.aestronglyMeasurable.stronglyMeasurableAtFilter cdensity.continuousAt
  have dphase (x : ℝ) : HasDerivAt phase
      (phase x * (k * ((‖h x‖ ^ 2 : ℝ) : ℂ) * Complex.I)) x :=
    (((dF x).ofReal_comp.const_mul k).mul_const Complex.I).cexp
  have dψ (x : ℝ) : deriv ψ x = deriv h x * phase x +
      h x * (phase x * (k * ((‖h x‖ ^ 2 : ℝ) : ℂ) * Complex.I)) :=
    (((smooth.differentiable one_ne_zero x).hasDerivAt).mul (dphase x)).deriv
  have cψ : Continuous ψ := ch.mul cphase
  have cψ' : Continuous (deriv ψ) := by
    rw [show deriv ψ = _ from funext dψ]
    fun_prop
  have integrand_cont (f : ℝ → ℂ) (cf : Continuous f) (cf' : Continuous (deriv f)) :
      Continuous (fun x => conj (f x) * D f x) := by
    unfold D
    fun_prop
  have unit_phase (x : ℝ) : conj (phase x) * phase x = 1 := by
    dsimp [phase]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have zero_angle : conj (k * (F x : ℂ) * Complex.I) + k * (F x : ℂ) * Complex.I = 0 := by
      rw [map_mul, map_mul, Complex.conj_I, show conj k = k from Complex.conj_ofReal _,
        Complex.conj_ofReal]
      ring
    rw [zero_angle, Complex.exp_zero]
  have difference (x : ℝ) : conj (ψ x) * D ψ x - conj (h x) * D h x =
      k * (ℏ : ℂ) * ((x * ‖h x‖ ^ 4 : ℝ) : ℂ) := by
    have hnorm : conj (h x) * h x = ((‖h x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have readout : D ψ x = phase x * (D h x +
        h x * (k * (ℏ : ℂ) * (x : ℂ) * ((‖h x‖ ^ 2 : ℝ) : ℂ))) := by
      simp only [D, dψ, ψ]
      have hI : Complex.I ^ 2 = -1 := by simpa [pow_two] using Complex.I_mul_I
      linear_combination -((ℏ : ℂ) * (x : ℂ) * h x * phase x * k *
        ((‖h x‖ ^ 2 : ℝ) : ℂ)) * hI
    rw [readout]
    simp only [ψ, map_mul]
    calc
      _ = (conj (phase x) * phase x) * (conj (h x) * D h x +
            (conj (h x) * h x) * (k * (ℏ : ℂ) * (x : ℂ) * ((‖h x‖ ^ 2 : ℝ) : ℂ))) -
            conj (h x) * D h x := by ring
      _ = _ := by rw [unit_phase, hnorm]; push_cast; ring
  rw [← intervalIntegral.integral_sub ((integrand_cont ψ cψ cψ').intervalIntegrable _ _)
    ((integrand_cont h ch ch').intervalIntegrable _ _)]
  simp_rw [difference]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
