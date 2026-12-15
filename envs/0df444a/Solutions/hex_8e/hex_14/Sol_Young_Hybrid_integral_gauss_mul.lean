-- Prove2me | solution 1 for Young.Hybrid.integral_gauss_mul
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:39:09.80545+00:00
-- url     : https://prove2.me/submissions/8ecfd977-8f77-4ec8-a10b-2a21eeff0d27

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

/-!
# A Gaussian form of Gallagher's lemma

For a finite sum `S(t) = ∑_n d_n e^{i t λ_n}` and `T > 0`,

`∫ e^{−π t²/T²} |S(t)|² dt = (T²/π) ∫ |∑_n d_n e^{−a (x − λ_n)²}|² dx`,  `a = T²/(2π)`

(`kernel_identity`). Both sides equal `T ∑_{m,n} d_m \bar d_n e^{−T²(λ_m − λ_n)²/(4π)}`. This turns
the mean square of `S` over `|t| ≤ T` into a mean square, over `x`, of sums whose coefficients
are concentrated on `|λ_n − x| ≲ 1/T`. It replaces Gallagher's lemma (which needs Plancherel
for step functions) in the proof of the hybrid large sieve.
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid





/-! ### The identity -/

section identity

variable (s : Finset ℕ) (d : ℕ → ℂ) (lam : ℕ → ℝ)

















end identity

end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid

/-- `∫ e^{−a(x−u)²} e^{−a(x−v)²} dx = √(π/(2a)) e^{−a(u−v)²/2}`. -/
theorem solution {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    ∫ x : ℝ, ((Real.exp (-a * (x - u) ^ 2) * Real.exp (-a * (x - v) ^ 2) : ℝ) : ℂ) =
      (Real.sqrt (Real.pi / (2 * a)) : ℂ) * cexp (-((a * (u - v) ^ 2 / 2 : ℝ) : ℂ)) := by
  have hb : (-(2 * a : ℂ)).re < 0 := by simp; positivity
  have h : ∀ x : ℝ, ((Real.exp (-a * (x - u) ^ 2) * Real.exp (-a * (x - v) ^ 2) : ℝ) : ℂ) =
      cexp (-(2 * a : ℂ) * x ^ 2 + (2 * a * (u + v) : ℂ) * x + (-(a * (u ^ 2 + v ^ 2)) : ℂ)) := by
    intro x
    rw [← Real.exp_add, ofReal_exp]
    congr 1
    push_cast; ring
  simp_rw [h]
  rw [integral_cexp_quadratic hb]
  have h1 : ((Real.pi : ℂ) / -(-(2 * a : ℂ))) = ((Real.pi / (2 * a) : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : ((Real.pi / (2 * a) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / (2 * a)) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity),
      Real.sqrt_eq_rpow]
  rw [h1, h2]
  congr 2
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  push_cast
  field_simp
  ring
