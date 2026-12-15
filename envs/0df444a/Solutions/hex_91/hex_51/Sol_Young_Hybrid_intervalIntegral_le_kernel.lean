-- Prove2me | solution 1 for Young.Hybrid.intervalIntegral_le_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:39:16.576436+00:00
-- url     : https://prove2.me/submissions/6c9f1ca1-2465-4774-97a8-ee751001774c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Mathlib

/-!
# The hybrid large sieve for the family `χθ`

`∫_{−T}^{T} ∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n ≤ N} c_n χθ(n) n^{it}|² dt
   ≪ (1 + log T) (Q²kT + N) ∑ |c_n|²`

(`hybridLargeSieve`). The proof: the Gaussian form of Gallagher's lemma (`kernel_identity`) turns the
`t`-integral into an `x`-integral of sums `∑_n c_n χθ(n) e^{−a(x − log n)²}`; for each `x` the terms
with `|x − log n| ≤ h` lie in an interval of length `≪ hN` and get the large sieve for the family
(`largeSieve_family`) with that length, and the others are damped by `e^{−a h²}`.
-/

open Finset ElliottHalberstam MeasureTheory

namespace Young.Hybrid

/-! ### Sums over the family -/



variable {Q k : ℕ}













/-! ### The large sieve for coefficients supported in an interval -/



/-! ### The pointwise bound in `x` -/













/-! ### Integrating over `x` -/

















/-! ### The hybrid large sieve -/



end Young.Hybrid



open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

/-- On `|t| ≤ T ≤ T'/2` the kernel `e^{−π t²/T'²}` is at least `1/3`. -/
theorem solution {T T' : ℝ} (hT : 0 ≤ T) (hTT : 2 * T ≤ T') (hT' : 0 < T')
    (f : ℝ → ℂ) (hf : Continuous f)
    (hint : Integrable (fun t : ℝ ↦ Real.exp (-(Real.pi / T' ^ 2) * t ^ 2) * ‖f t‖ ^ 2)) :
    ∫ t in -T..T, ‖f t‖ ^ 2 ≤
      3 * ∫ t : ℝ, Real.exp (-(Real.pi / T' ^ 2) * t ^ 2) * ‖f t‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
  have hcont : Continuous fun t ↦ ‖f t‖ ^ 2 := by fun_prop
  have hpt : ∀ t ∈ Set.Ioc (-T) T,
      ‖f t‖ ^ 2 ≤ 3 * (Real.exp (-(Real.pi / T' ^ 2) * t ^ 2) * ‖f t‖ ^ 2) := by
    intro t ht
    have ht2 : t ^ 2 ≤ T ^ 2 := by
      rw [← sq_abs t, ← sq_abs T]; exact pow_le_pow_left₀ (abs_nonneg _)
        (by rw [abs_of_nonneg hT, abs_le]; exact ⟨ht.1.le, ht.2⟩) 2
    have h1 : Real.pi / T' ^ 2 * t ^ 2 ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      have := Real.pi_lt_d2
      nlinarith
    have h2 : Real.exp (-1) ≤ Real.exp (-(Real.pi / T' ^ 2) * t ^ 2) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : 1 ≤ 3 * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1)]
      have := Real.exp_one_lt_d9; linarith
    have h4 : 0 ≤ ‖f t‖ ^ 2 := by positivity
    nlinarith
  calc ∫ t in Set.Ioc (-T) T, ‖f t‖ ^ 2
      ≤ ∫ t in Set.Ioc (-T) T, 3 * (Real.exp (-(Real.pi / T' ^ 2) * t ^ 2) * ‖f t‖ ^ 2) :=
        setIntegral_mono_on ((hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
          (hint.const_mul 3).integrableOn measurableSet_Ioc hpt
    _ ≤ _ := setIntegral_le_integral (hint.const_mul 3)
          (Filter.Eventually.of_forall fun t ↦ by positivity)
