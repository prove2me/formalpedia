-- Prove2me | solution 1 for TokenSignal.Asymmetry.cara_normal_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:59:01.17335+00:00
-- url     : https://prove2.me/submissions/fa1525d1-fd17-4806-b45b-cc3e74b64773

import Mathlib
import Definitions.hex_fe.hex_d5.Def_TokenSignal_Asymmetry_Model

/-!
# Equation (38): the CARA-normal closed form

Expected CARA utility of an affine function of a Gaussian variable is computed from the
Laplace transform of the Gaussian law.  With revenue `x ∼ N(μ_i, σ²)` and terminal wealth
`α * ER_j + (1 - α) * x / 4 - C - I`, this gives the certainty equivalent `V_{ij}(α) - C - I`.
-/

open TokenSignal.Asymmetry

namespace TokenSignalAsymmetrySol49

open MeasureTheory ProbabilityTheory

/-- Laplace transform of a real Gaussian law:
`∫ exp (t * x) dN(m, v)(x) = exp (m * t + v * t ^ 2 / 2)`. -/
theorem laplace_gaussianReal (m : ℝ) (v : NNReal) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂gaussianReal m v = Real.exp (m * t + v * t ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := m) (v := v)) t
  simpa only [mgf, id_eq] using h

/-- Expected CARA utility of an affine function `a + b * x` of a Gaussian variable. -/
theorem integral_cara_gaussianReal (m : ℝ) (v : NNReal) (g a b : ℝ) :
    ∫ x, cara g (a + b * x) ∂gaussianReal m v
      = g⁻¹ - g⁻¹ * (Real.exp (-(g * a)) *
          Real.exp (m * (-(g * b)) + v * (-(g * b)) ^ 2 / 2)) := by
  -- pointwise, the exponential splits into a constant factor and `exp (t * x)`, `t = -(g * b)`
  have hfun : (fun x : ℝ => cara g (a + b * x))
      = fun x : ℝ => g⁻¹ - g⁻¹ * (Real.exp (-(g * a)) * Real.exp (-(g * b) * x)) := by
    funext x
    unfold cara
    rw [← Real.exp_add]
    congr 3
    ring
  -- the non-constant part is integrable against the Gaussian law
  have hint : Integrable
      (fun x : ℝ => g⁻¹ * (Real.exp (-(g * a)) * Real.exp (-(g * b) * x)))
      (gaussianReal m v) :=
    ((integrable_exp_mul_gaussianReal (-(g * b))).const_mul _).const_mul _
  -- linearity, total mass one, and the Laplace transform
  rw [hfun, integral_sub (integrable_const _) hint, integral_const, integral_const_mul,
    integral_const_mul, laplace_gaussianReal, probReal_univ, one_smul]

/-- The mean of the revenue law of type `j` is `μ j`. -/
theorem integral_id_revLaw (P : Params) (j : Ty) : ∫ x, x ∂revLaw P j = P.μ j :=
  integral_id_gaussianReal

/-- Expected revenue is a quarter of the mean. -/
theorem ER_eq (P : Params) (j : Ty) : ER P j = P.μ j / 4 := by
  unfold ER
  rw [integral_div, integral_id_revLaw]

/-- Expected CARA utility of an affine function of revenue of type `i`;
the variance parameter of the revenue law is `σ ^ 2`. -/
theorem integral_cara_revLaw (P : Params) (i : Ty) (g a b : ℝ) :
    ∫ x, cara g (a + b * x) ∂revLaw P i
      = g⁻¹ - g⁻¹ * (Real.exp (-(g * a)) *
          Real.exp (P.μ i * (-(g * b)) + P.σ ^ 2 * (-(g * b)) ^ 2 / 2)) :=
  integral_cara_gaussianReal (P.μ i) ⟨P.σ ^ 2, sq_nonneg _⟩ g a b

end TokenSignalAsymmetrySol49

theorem solution (P : Params) (hS : P.Standing) :
    (∀ j : Ty, ER P j = P.μ j / 4) ∧
    (∀ (i j : Ty) (α : ℝ), 0 ≤ α → α ≤ 1 →
      U P i j α = P.γ⁻¹ - P.γ⁻¹ * Real.exp (-(P.γ * (V P i j α - P.C - P.I)))) := by
  -- the standing assumptions play no role in the computation below
  have _ := hS
  refine ⟨TokenSignalAsymmetrySol49.ER_eq P, ?_⟩
  intro i j α _ _
  -- terminal wealth is affine in revenue: `a + b * x` with
  -- `a = α * (μ j / 4) - C - I` and `b = (1 - α) / 4`
  have hfun : (fun x : ℝ => cara P.γ (α * ER P j + (1 - α) * (x / 4) - P.C - P.I))
      = fun x : ℝ => cara P.γ ((α * (P.μ j / 4) - P.C - P.I) + ((1 - α) / 4) * x) := by
    funext x
    rw [TokenSignalAsymmetrySol49.ER_eq]
    congr 1
    ring
  -- the exponent delivered by the Gaussian computation is `-γ (V - C - I)`
  have hexp : -(P.γ * (α * (P.μ j / 4) - P.C - P.I))
      + (P.μ i * (-(P.γ * ((1 - α) / 4))) + P.σ ^ 2 * (-(P.γ * ((1 - α) / 4))) ^ 2 / 2)
      = -(P.γ * (V P i j α - P.C - P.I)) := by
    unfold V
    ring
  unfold U
  rw [hfun, TokenSignalAsymmetrySol49.integral_cara_revLaw, ← Real.exp_add, hexp]
