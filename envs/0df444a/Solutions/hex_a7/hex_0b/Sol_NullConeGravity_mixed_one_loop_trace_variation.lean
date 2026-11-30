-- Prove2me | solution 1 for NullConeGravity.mixed_one_loop_trace_variation
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:44:48.3916+00:00
-- url     : https://prove2.me/submissions/620b9bcc-1d6c-48b1-ac35-06f5629e1755

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

theorem solution {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [HasSummableGeomSeries R]
    (trace : R →L[ℝ] ℂ) (K dSourceK : ℝ → R) (dLogMeasure : ℝ → ℂ)
    (x hbar : ℝ) (u : Rˣ) (hu : K x = (u : R))
    (dK ddK : R) (ddLogMeasure : ℂ)
    (hK : HasDerivAt K dK x) (hSource : HasDerivAt dSourceK ddK x)
    (hMeasure : HasDerivAt dLogMeasure ddLogMeasure x) :
    let inverse : R := (↑(u⁻¹) : R)
    let factor : ℂ := Complex.I * (hbar : ℂ)
    HasDerivAt
      (fun t => (factor / 2) * trace (Ring.inverse (K t) * dSourceK t) -
        factor * dLogMeasure t)
      ((factor / 2) * trace (inverse * ddK - inverse * dK * inverse * dSourceK x) -
        factor * ddLogMeasure) x := by
  intro inverse factor
  have hInverse : HasDerivAt (fun t => Ring.inverse (K t)) (-(inverse * dK * inverse)) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, inverse] using
      (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq x hK hu.symm
  have hTrace :
      HasDerivAt (fun t => trace (Ring.inverse (K t) * dSourceK t))
        (trace (inverse * ddK - inverse * dK * inverse * dSourceK x)) x := by
    simpa only [Function.comp_def, Pi.mul_apply, hu, Ring.inverse_unit, inverse,
      neg_mul, sub_eq_add_neg, add_comm] using
      trace.hasFDerivAt.comp_hasDerivAt x (hInverse.mul hSource)
  exact HasDerivAt.sub (hTrace.const_mul (factor / 2)) (hMeasure.const_mul factor)
