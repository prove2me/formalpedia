-- Prove2me | solution 1 for Kyprianou.Ch07.firstSecondIntegratedComplexExponentialV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T16:35:29.411148+00:00
-- url     : https://prove2.me/submissions/919b4397-bdf1-406b-b950-7aac3ae42099

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- First and second integrated exponential identities. -/
theorem solution (c : ℂ) (z : ℝ) :
    c * (∫ x in (0:ℝ)..z, Complex.exp (c*(x:ℂ))) = Complex.exp (c*(z:ℂ)) - 1 ∧
    c^2 * (∫ x in (0:ℝ)..z, (↑(z-x):ℂ)*Complex.exp (c*(x:ℂ))) =
      Complex.exp (c*(z:ℂ)) - 1 - c*(z:ℂ) := by
  have hcast (x : ℝ) : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := by
    exact Complex.ofRealCLM.hasDerivAt (x := x)
  have he (x : ℝ) : HasDerivAt (fun y : ℝ => Complex.exp (c*(y:ℂ)))
      (c*Complex.exp (c*(x:ℂ))) x := by
    convert ((hcast x).const_mul c).cexp using 1 <;> ring
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => he x) ((by fun_prop : Continuous (fun x : ℝ => c*Complex.exp (c*(x:ℂ)))).intervalIntegrable 0 z)
    simpa using h
  · rw [← intervalIntegral.integral_const_mul]
    let F (x : ℝ) := (1+c*(↑(z-x):ℂ))*Complex.exp (c*(x:ℂ))
    have hF (x : ℝ) : HasDerivAt F
        (c^2*((↑(z-x):ℂ)*Complex.exp (c*(x:ℂ)))) x := by
      have h := ((hasDerivAt_const x (1:ℂ)).add
        (((hasDerivAt_const x (z:ℂ)).sub (hcast x)).const_mul c)).mul (he x)
      convert h using 1 <;> try rfl
      · funext y
        dsimp [F]
        push_cast
        ring
      · change c^2*((↑(z-x):ℂ)*Complex.exp (c*(x:ℂ))) = _
        simp only [Pi.add_apply,Pi.sub_apply,Complex.ofReal_sub]
        ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hF x) ((by fun_prop : Continuous (fun x : ℝ => c^2*((↑(z-x):ℂ)*Complex.exp (c*(x:ℂ))))).intervalIntegrable 0 z)
    change (∫ x in (0:ℝ)..z, c^2*((↑(z-x):ℂ)*Complex.exp (c*(x:ℂ)))) = _ at h
    rw [h]
    simp [F]
    ring
