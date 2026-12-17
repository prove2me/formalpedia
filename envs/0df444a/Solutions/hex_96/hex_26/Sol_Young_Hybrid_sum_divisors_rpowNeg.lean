-- Prove2me | solution 1 for Young.Hybrid.sum_divisors_rpowNeg
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:53.676668+00:00
-- url     : https://prove2.me/submissions/2361649d-19d5-4c1b-995d-5028a0d49f67

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_7f.hex_41.Def_Young_Hybrid_Multiplicity
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

/-!
# Multiplicity of the outer tuples (Theorem 1.5, stage C: (4.25))

For a fixed modulus `q₁`, the outer tuple `outer q₁ q₂` depends only on the `q₁`-smooth part of
`q₂` (`outer_eq_sp`). So the number of outer tuples met as `q₂` runs over `[1, Q]` is at most
the number of `q₁`-smooth `g ≤ Q`, which is `≪_ε (q₁ Q)^ε` by Rankin's trick
(`card_smooth_le`): `#{g ≤ Q} ≤ Q^ε Σ_{g | q₁^Q} g^{-ε} = Q^ε ∏_{p | q₁} Σ_e p^{-eε}`.
-/

open Finset Real

namespace Young.Hybrid

/-! ### Rankin's trick -/



theorem rpowNeg_apply {ε : ℝ} {d : ℕ} (hd : d ≠ 0) : rpowNeg ε d = (d : ℝ) ^ (-ε) := by
  simp [rpowNeg, hd]

theorem isMultiplicative_rpowNeg (ε : ℝ) : (rpowNeg ε).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [rpowNeg], fun {m n} hm hn _ ↦ ?_⟩
  rw [rpowNeg_apply hm, rpowNeg_apply hn, rpowNeg_apply (mul_ne_zero hm hn), Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]









/-! ### The outer tuple depends only on smooth parts -/



























end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- `Σ_{d | m} d^{-ε} = ∏_{p^k ∥ m} Σ_{e ≤ k} p^{-eε}`. -/
theorem solution {ε : ℝ} {m : ℕ} (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, (d : ℝ) ^ (-ε) =
      ∏ p ∈ m.primeFactors, ∑ e ∈ range (m.factorization p + 1), ((p : ℝ) ^ (-ε)) ^ e := by
  have hF := ((ArithmeticFunction.isMultiplicative_zeta.natCast (R := ℝ)).mul
    (isMultiplicative_rpowNeg ε)).multiplicative_factorization _ hm
  rw [ArithmeticFunction.coe_zeta_mul_apply, Finsupp.prod, Nat.support_factorization] at hF
  have e1 : ∑ d ∈ m.divisors, (d : ℝ) ^ (-ε) = ∑ d ∈ m.divisors, rpowNeg ε d :=
    sum_congr rfl fun d hd ↦ (rpowNeg_apply (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))).symm
  rw [e1, hF]
  refine prod_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.divisors_prime_pow hpp, sum_map]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [rpowNeg_apply (pow_ne_zero _ hpp.ne_zero), Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_comm]
