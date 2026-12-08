-- Prove2me | solution 1 for Noba2018.Periodic.normalizedLaplaceByParts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:33:27.526992+00:00
-- url     : https://prove2.me/submissions/5c36ead3-7310-42c5-88bc-70b6a749cb07

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The exponentially weighted second derivative can be expressed in terms of its
value at the lower endpoint and a shifted Laplace transform of the third derivative. -/
theorem solution (f df : ℝ → ℝ) (b θ : ℝ)
    (hD : ∀ y ≥ b, HasDerivAt f (df y) y)
    (hf : IntegrableOn (fun y => Real.exp (-θ*(y-b))*f y) (Ioi b))
    (hdf : IntegrableOn (fun y => Real.exp (-θ*(y-b))*df y) (Ioi b))
    (hlim : Tendsto (fun y => Real.exp (-θ*(y-b))*f y) atTop (𝓝 0)) :
    -θ*(∫ y in Ioi b, Real.exp (-θ*(y-b))*f y) =
      -(f b + ∫ y in Ioi b, Real.exp (-θ*(y-b))*df y) := by
  have hd (y : ℝ) (hy : b ≤ y) :
      HasDerivAt (fun z => Real.exp (-θ*(z-b))*f z)
        ((-θ)*(Real.exp (-θ*(y-b))*f y) + Real.exp (-θ*(y-b))*df y) y := by
    have he : HasDerivAt (fun z : ℝ => Real.exp (-θ*(z-b)))
        ((-θ)*Real.exp (-θ*(y-b))) y := by
      simpa [id_eq,mul_comm] using ((((hasDerivAt_id y).sub_const b).const_mul (-θ)).exp)
    simpa only [mul_assoc, Pi.mul_def] using he.mul (hD y hy)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((hf.const_mul (-θ)).add hdf) hlim
  rw [integral_add (hf.const_mul (-θ)) hdf, integral_const_mul] at he
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, zero_sub] at he
  linarith

#print axioms solution
