-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.step_1_diffusion_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:16:24.501171+00:00
-- url     : https://prove2.me/submissions/b37d3beb-ef51-44b3-a74a-72deb6f50bb2

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace DCoef
open SmoothAmbEq.Gaussian

lemma gz_x (M : Model) (c : Coeffs) (z t x β : ℝ) :
    HasDerivAt (fun y => gz M c z t y β)
      (gz M c z t x β * (-M.k * Real.exp (M.r * (M.T - t)))) x := by
  have h1 : HasDerivAt (fun y => -M.k * Real.exp (M.r * (M.T - t)) * y + fz c z t β)
      (-M.k * Real.exp (M.r * (M.T - t))) x := by
    simpa using ((hasDerivAt_id x).const_mul (-M.k * Real.exp (M.r * (M.T - t)))).add_const
      (fz c z t β)
  have h2 := (h1.exp).const_mul (-(1 / M.k))
  unfold gz
  exact h2.congr_deriv (by ring)

lemma gz_b (M : Model) (c : Coeffs) (z t x β : ℝ) :
    HasDerivAt (fun b => gz M c z t x b)
      (gz M c z t x β * (c.m₁ t * β + c.m₂ t * z + c.m₄ t)) β := by
  have h1 : HasDerivAt (fun b => -M.k * Real.exp (M.r * (M.T - t)) * x + fz c z t b)
      (c.m₁ t * β + c.m₂ t * z + c.m₄ t) β := by
    unfold fz
    have := ((((hasDerivAt_pow 2 β).const_mul (1 / 2 * c.m₁ t)).add
      (((hasDerivAt_id β).const_mul (c.m₂ t)).mul_const z)).add_const (1 / 2 * c.m₃ t * z ^ 2)).add
      ((hasDerivAt_id β).const_mul (c.m₄ t))
    have := ((this.add_const (c.m₅ t * z)).add_const (c.m₆ t)).const_add
      (-M.k * Real.exp (M.r * (M.T - t)) * x)
    exact this.congr_deriv (by first | ring | (norm_num; ring) | norm_num)
  have h2 := (h1.exp).const_mul (-(1 / M.k))
  unfold gz
  exact h2.congr_deriv (by ring)

theorem solution_aux (M : Model) (c : Coeffs) (z t x β : ℝ) :
    deriv (fun y => gz M c z t y β) x * piStar M c t x β * M.σ
      + deriv (fun b => gz M c z t x b) β * (M.σ)⁻¹ * M.ζ t
    = gz M c z t x β * (M.σ)⁻¹ *
      ((-(a₁ M t (c.m₂ t) (c.m₃ t) + M.ζ t * c.m₁ t) + M.ζ t * c.m₁ t) * β
        + (M.r * (a₁ M t (c.m₂ t) (c.m₃ t) + M.ζ t * c.m₁ t) + M.ζ t * c.m₂ t * z
          + M.ζ t * c.m₄ t)) := by
  have hσ := M.hσ; have hk := M.hk
  rw [(gz_x M c z t x β).deriv, (gz_b M c z t x β).deriv]
  unfold piStar
  have hE : Real.exp (M.r * (M.T - t)) ≠ 0 := (Real.exp_pos _).ne'
  rw [show Real.exp (-M.r * (M.T - t)) = (Real.exp (M.r * (M.T - t)))⁻¹ by
    rw [← Real.exp_neg]; ring_nf]
  field_simp
  ring
end DCoef

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (c : Coeffs) (z t x β : ℝ) :
    deriv (fun y => gz M c z t y β) x * piStar M c t x β * M.σ
      + deriv (fun b => gz M c z t x b) β * (M.σ)⁻¹ * M.ζ t
    = gz M c z t x β * (M.σ)⁻¹ *
      ((-(a₁ M t (c.m₂ t) (c.m₃ t) + M.ζ t * c.m₁ t) + M.ζ t * c.m₁ t) * β
        + (M.r * (a₁ M t (c.m₂ t) (c.m₃ t) + M.ζ t * c.m₁ t) + M.ζ t * c.m₂ t * z
          + M.ζ t * c.m₄ t)) :=
  DCoef.solution_aux M c z t x β
