-- Prove2me | solution 1 for Young.Hybrid.integral_kernel_expSum
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:39:45.140565+00:00
-- url     : https://prove2.me/submissions/213543a7-3b90-4ae8-8f71-753b192e71c4

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Theorems.hex_ff.hex_0d.Thm_Young_Hybrid_integral_kernel_exp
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





theorem normSq_cast_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [mul_conj, normSq_eq_norm_sq]











end identity

end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid
variable (s : Finset ℕ) (d : ℕ → ℂ) (lam : ℕ → ℝ)

/-- The `t`-side, expanded. -/
theorem solution {T : ℝ} (hT : 0 < T) :
    ((∫ t : ℝ, Real.exp (-(Real.pi / T ^ 2) * t ^ 2) * ‖expSum s d lam t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, d m * (starRingEnd ℂ) (d n) *
        (T * cexp (-((T ^ 2 * (lam m - lam n) ^ 2 / (4 * Real.pi) : ℝ) : ℂ))) := by
  have hb : (-((Real.pi / T ^ 2 : ℝ) : ℂ)).re < 0 := by
    simp only [neg_re, ofReal_re, Left.neg_neg_iff]; positivity
  have h : ∀ t : ℝ, ((Real.exp (-(Real.pi / T ^ 2) * t ^ 2) * ‖expSum s d lam t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, d m * (starRingEnd ℂ) (d n) *
        cexp (-((Real.pi / T ^ 2 : ℝ) : ℂ) * t ^ 2 + ((lam m - lam n : ℝ) * I) * t + 0) := by
    intro t
    rw [ofReal_mul, normSq_cast_eq, expSum, map_sum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, ← exp_conj, ofReal_exp]
    have e : cexp (-((Real.pi / T ^ 2 : ℝ) : ℂ) * t ^ 2 + ((lam m - lam n : ℝ) * I) * t + 0) =
        cexp ((-(Real.pi / T ^ 2) * t ^ 2 : ℝ)) * (cexp ((t * lam m : ℝ) * I) *
          cexp ((starRingEnd ℂ) ((t * lam n : ℝ) * I))) := by
      rw [← exp_add, ← exp_add]
      congr 1
      simp only [map_mul, conj_ofReal, conj_I]
      push_cast; ring
    rw [e]; ring
  simp_rw [← integral_complex_ofReal, h]
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦
    (integrable_cexp_quadratic' hb _ _).const_mul _]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum _ fun n _ ↦ (integrable_cexp_quadratic' hb _ _).const_mul _]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [integral_const_mul, integral_kernel_exp hT]
