-- Prove2me | solution 1 for Young.Hybrid.LFunctionTrivChar_growth
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:18:25.122472+00:00
-- url     : https://prove2.me/submissions/9c4bb0c4-dd57-4442-ae77-2fbc761b0ddc

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_4f.hex_90.Thm_Young_Hybrid_zeta_growth
import Mathlib

/-!
# Polynomial growth of Dirichlet series with periodic coefficients (Theorem 1.5, stage B)

Let `f : ℕ → ℂ` be `N`-periodic with `Σ_{k=1}^N f(k) = 0`. Write `S(n) = Σ_{k ≤ n} f(k)`,
`c₀ = (1/N) Σ_{j=1}^N S(j)` and `T(n) = Σ_{j ≤ n} (S(j) - c₀)`. Both `S` and `T` are periodic,
hence bounded. Summing by parts twice,
`Σ f(n) n^{-s} = c₀ + Σ_n T(n) (n^{-s} - 2(n+1)^{-s} + (n+2)^{-s})` for `Re s > 1`
(`LSeries_eq_c0_add`), and the right side is holomorphic on `Re s > -1`, where the second difference
is `≪ |s||s+1| n^{-Re s - 2}`. Hence the continuation is `≪ 1 + |s||s+1|` on `Re s ≥ -1/2`.
-/

open Finset Complex

namespace Young.Hybrid

section Periodic

variable {N : ℕ} (f : ℕ → ℂ)









variable {f}









end Periodic

/-! ### The second summation by parts -/









variable {f : ℕ → ℂ}













/-! ### The second difference is small -/







/-! ### The continuation and its growth -/













/-! ### Dirichlet `L`-functions -/





/-! ### The Riemann zeta function, through `η(s) = (1 - 2^{1-s}) ζ(s)` -/















end Young.Hybrid



open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

/-- **Growth of the trivial-character `L`-function** mod `N` on `Re s ≥ -1/2`, `s ≠ 1`. -/
theorem solution (N : ℕ) [NeZero N] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s ≠ 1 →
      ‖DirichletCharacter.LFunctionTrivChar N s‖ ≤ C * ((1 + ‖s‖) ^ 2 + ‖s - 1‖⁻¹) := by
  obtain ⟨C, hC, hz⟩ := zeta_growth
  set P : ℝ := ∏ p ∈ N.primeFactors, (1 + (p : ℝ))
  have hP : 0 ≤ P := prod_nonneg fun p _ ↦ by positivity
  refine ⟨P * (C + 1), by positivity, fun s hs hs1 ↦ ?_⟩
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1, norm_mul]
  have hprod : ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ P := by
    rw [norm_prod]
    refine Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun p hp ↦ ?_)
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have hp0 : (0 : ℝ) < p := by linarith
    have : ‖(p : ℂ) ^ (-s)‖ ≤ p := by
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, norm_cpow_eq_rpow_re_of_pos hp0]
      calc (p : ℝ) ^ (-s).re ≤ (p : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hp1 (by simp; linarith)
        _ = p := Real.rpow_one _
    calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 1 + p := by rw [norm_one]; linarith
  have hzs := hz s hs hs1
  have h1 : 0 ≤ (1 + ‖s‖) ^ 2 := by positivity
  have h2 : 0 ≤ ‖s - 1‖⁻¹ := by positivity
  have hz' : ‖riemannZeta s‖ ≤ (C + 1) * ((1 + ‖s‖) ^ 2 + ‖s - 1‖⁻¹) := by nlinarith
  calc _ ≤ P * ((C + 1) * ((1 + ‖s‖) ^ 2 + ‖s - 1‖⁻¹)) :=
        mul_le_mul hprod hz' (norm_nonneg _) hP
    _ = _ := by ring
