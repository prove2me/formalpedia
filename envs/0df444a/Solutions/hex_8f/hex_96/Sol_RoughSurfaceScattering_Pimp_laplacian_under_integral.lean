-- Prove2me | solution 1 for RoughSurfaceScattering.Pimp_laplacian_under_integral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T09:35:25.529096+00:00
-- url     : https://prove2.me/submissions/9b25c8e1-525b-41b4-9abf-3faea688ff4c

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_3d.hex_78.Thm_RoughSurfaceScattering_laplacian_integral_Ioi_of_dominated
import Theorems.hex_51.hex_97.Thm_RoughSurfaceScattering_Pimp_integrand_local_C2_bounds

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (k : ℝ) (hk : 0 < k) (r x : R2) (hx : r 1 < x 1) :
    Laplacian.laplacian (fun x' => Pimp k 1 (x' - r)) x + (k : ℂ) ^ 2 * Pimp k 1 (x - r) =
      ∫ t in Set.Ioi (0 : ℝ), (Laplacian.laplacian ((fun x' : R2 => (((‖x' - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖x' - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖x' - r‖ * (t)) : ℝ) : ℂ) *
          ((‖x' - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (x' - r) 1 * (1 + Complex.I * (t))) /
          ((((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖x' - r‖ : ℂ) * (t : ℝ) - Complex.I * (‖x' - r‖ + ((1 : ℝ) : ℂ) * (x' - r) 1)) ^ 2)))) : R2 → ℂ) x +
      (k : ℂ) ^ 2 * (((‖x - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖x - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖x - r‖ * (t)) : ℝ) : ℂ) *
          ((‖x - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (x - r) 1 * (1 + Complex.I * (t))) /
          ((((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖x - r‖ : ℂ) * (t : ℝ) - Complex.I * (‖x - r‖ + ((1 : ℝ) : ℂ) * (x - r) 1)) ^ 2)))) ∧
    IntegrableOn (fun t : ℝ => (Laplacian.laplacian ((fun x' : R2 => (((‖x' - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖x' - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖x' - r‖ * (t)) : ℝ) : ℂ) *
          ((‖x' - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (x' - r) 1 * (1 + Complex.I * (t))) /
          ((((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖x' - r‖ : ℂ) * (t : ℝ) - Complex.I * (‖x' - r‖ + ((1 : ℝ) : ℂ) * (x' - r) 1)) ^ 2)))) : R2 → ℂ) x +
      (k : ℂ) ^ 2 * (((‖x - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖x - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖x - r‖ * (t)) : ℝ) : ℂ) *
          ((‖x - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (x - r) 1 * (1 + Complex.I * (t))) /
          ((((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖x - r‖ : ℂ) * (t : ℝ) - Complex.I * (‖x - r‖ + ((1 : ℝ) : ℂ) * (x - r) 1)) ^ 2))))) (Set.Ioi 0) := by
  obtain ⟨ε, hε, bound, hb, hC, hle⟩ := Pimp_integrand_local_C2_bounds k hk r x hx
  obtain ⟨h1, h2, h3⟩ := laplacian_integral_Ioi_of_dominated _ x ε hε bound hb hC hle
  have hP : (fun x' : R2 => Pimp k 1 (x' - r)) = fun y => ∫ t in Set.Ioi (0 : ℝ),
      (((‖y - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖y - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖y - r‖ * (t)) : ℝ) : ℂ) *
          ((‖y - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (y - r) 1 * (1 + Complex.I * (t))) /
          ((((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖y - r‖ : ℂ) * (t : ℝ) - Complex.I * (‖y - r‖ + ((1 : ℝ) : ℂ) * (y - r) 1)) ^ 2))) := by
    funext y
    rw [integral_const_mul]
    simp only [Pimp, mul_div_assoc]
  have h3' := h3.const_mul ((k : ℂ) ^ 2)
  refine ⟨?_, h2.add h3'⟩
  have hx' := congrFun hP x
  simp only at hx'
  rw [integral_add h2 h3', integral_const_mul, ← h1, hx', hP]
