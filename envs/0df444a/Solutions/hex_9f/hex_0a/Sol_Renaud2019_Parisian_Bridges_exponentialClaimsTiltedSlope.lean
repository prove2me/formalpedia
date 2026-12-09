-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.exponentialClaimsTiltedSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:10:28.667389+00:00
-- url     : https://prove2.me/submissions/d30a6091-7564-48d9-b5bc-b0cbd3a2c066

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Filter Set
open scoped Topology
noncomputable section

theorem solution (p θ k a c : ℝ) (hp : 0 < p) (hθ : 0 < θ) (hk : 0 < k)
    (hc : 0 < c) (W Z : ℝ → ℝ)
    (hW : ∀ x ≥ 0, W x = a-c*Real.exp (-k*x))
    (hZ : ∀ x : ℝ, Z x = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y))) :
    (∀ x ≥ 0, θ*Z x-p*W x = p*c*k/(θ+k)*Real.exp (-k*x)) ∧
    (∀ x ≥ 0, 0 < θ*Z x-p*W x) ∧
    Tendsto (fun x => θ*Z x-p*W x) atTop (𝓝 0) := by
  have hsum : 0 < θ+k := add_pos hθ hk
  have he (x : ℝ) (hx : 0 ≤ x) : θ*Z x-p*W x = p*c*k/(θ+k)*Real.exp (-k*x) := by
    have H (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
        Real.exp (-θ*y)*W (x+y) = a*Real.exp (-θ*y) -
          (c*Real.exp (-k*x))*Real.exp (-(θ+k)*y) := by
      rw [hW (x+y) (add_nonneg hx (le_of_lt (mem_Ioi.mp hy))),
        show -k*(x+y) = -k*x + -k*y by ring,
        show -(θ+k)*y = -θ*y + -k*y by ring, Real.exp_add, Real.exp_add, mul_sub]
      ring
    have h₀ : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hθ) 0
    have h₁ : IntegrableOn (fun y : ℝ => Real.exp (-(θ+k)*y)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hsum) 0
    have hv (r : ℝ) (hr : 0 < r) :
        (∫ y in Ioi (0 : ℝ), Real.exp (-r*y)) = r⁻¹ := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
      simp
    rw [hZ x, hW x hx, setIntegral_congr_fun measurableSet_Ioi H,
      integral_sub (h₀.const_mul _) (h₁.const_mul _), integral_const_mul, integral_const_mul,
      hv θ hθ, hv (θ+k) hsum]
    field_simp [hθ.ne', hsum.ne']
    <;> ring
  refine ⟨he, fun x hx => by rw [he x hx]; positivity, ?_⟩
  have hbot : Tendsto (fun x : ℝ => -k*x) atTop atBot := by
    apply tendsto_atBot.2
    intro m
    filter_upwards [eventually_ge_atTop ((-m)/k)] with x hx
    have hh := (div_le_iff₀ hk).1 hx
    linarith
  have hlim := (Real.tendsto_exp_atBot.comp hbot).const_mul (p*c*k/(θ+k))
  apply (show Tendsto (fun x => p*c*k/(θ+k)*Real.exp (-k*x)) atTop (𝓝 0)
    from by simpa [Function.comp_def] using hlim).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (he x hx).symm
