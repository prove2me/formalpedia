-- Prove2me | solution 1 for Young.Hybrid.hybridLargeSieve
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:45:50.162984+00:00
-- url     : https://prove2.me/submissions/1462a88d-c533-4645-ba2d-c8ed6fd466bc

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Theorems.hex_a7.hex_83.Thm_Young_Hybrid_hybrid_aux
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

/-- **The hybrid large sieve for the family `χθ`.** For `Q, k ≥ 1` and `T ≥ 1`,
`∫_{−T}^{T} ∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n=1}^{N} c_n χ(n) θ(n) n^{it}|² dt
  ≤ 3100 (1 + log T) (Q²kT + N) ∑ |c_n|²`. -/
theorem solution (hQ : 1 ≤ Q) (hk : 1 ≤ k) (N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 1 ≤ T) :
    famSum Q k (fun q χ θ ↦ ∫ t in -T..T,
        ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      3100 * (1 + Real.log T) * ((Q : ℝ) ^ 2 * k * T + N) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
  set L : ℝ := 7 + 2 * Real.log T with hL
  set T' : ℝ := 2 * T + L with hT'
  set h : ℝ := L / T' with hh
  set X : ℝ := (Q : ℝ) ^ 2 * k with hX
  set S : ℝ := ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 with hS
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hT
  have hlogT : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T); linarith
  have hL7 : 7 ≤ L := by linarith
  have hT'0 : 0 < T' := by linarith
  have hh0 : 0 ≤ h := by positivity
  have hhT : h * T' = L := by rw [hh]; field_simp
  have hh1 : h ≤ 1 := by rw [hh, div_le_one hT'0]; linarith
  have hT'L : T' ≤ 3 * L * T := by
    nlinarith only [hT', mul_nonneg (sub_nonneg.2 hT) (by linarith : (0 : ℝ) ≤ 3 * L - 2), hL7]
  have hX1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [hX]; nlinarith
  have hS0 : 0 ≤ S := by positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- the far terms: `T' e^{−a h²} ≤ 1`
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hexp1 : Real.exp (-(T' ^ 2 / (2 * Real.pi)) * h ^ 2) ≤ Real.exp (-L) := by
    apply Real.exp_le_exp.2
    have e : T' ^ 2 / (2 * Real.pi) * h ^ 2 = L ^ 2 / (2 * Real.pi) := by
      rw [← hhT]; field_simp
    rw [neg_mul, e, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith : 2 * Real.pi ≤ L) (by linarith : (0 : ℝ) ≤ L)]
  have hexp2 : T' * Real.exp (-L) ≤ 1 := by
    have e7 : (32 : ℝ) ≤ Real.exp 7 := by
      have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7); norm_num at this; linarith
    have eL : Real.exp L = Real.exp 7 * T ^ 2 := by
      rw [hL, Real.exp_add, show 2 * Real.log T = Real.log (T ^ 2) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _), eL]
    have hTT : T ≤ T ^ 2 := by nlinarith only [hT]
    have h32 := mul_le_mul_of_nonneg_right e7 (sq_nonneg T)
    linarith
  have hfar : T' * Real.exp (-(T' ^ 2 / (2 * Real.pi)) * h ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hexp1 hT'0.le).trans hexp2
  -- the near terms: `e^{2h} − 1 ≤ 15 h`
  have hE : Real.exp (2 * h) - 1 ≤ 15 * h := by
    have h1 : Real.exp (2 * h) - 1 ≤ 2 * h * Real.exp (2 * h) := by
      have := Real.add_one_le_exp (-(2 * h))
      have h3 : Real.exp (-(2 * h)) * Real.exp (2 * h) = 1 := by
        rw [← Real.exp_add]; simp
      have h6 := mul_le_mul_of_nonneg_right this (Real.exp_pos (2 * h)).le
      rw [h3] at h6
      linarith
    have h2 : Real.exp (2 * h) ≤ 7.5 := by
      have h4 : Real.exp (2 * h) ≤ Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
      have := Real.exp_one_lt_d9
      have h5 : Real.exp 1 ^ 2 ≤ 7.5 := by nlinarith only [this, Real.exp_pos 1]
      linarith
    nlinarith only [h1, mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * h)]
  have hE0 : 0 ≤ Real.exp (2 * h) - 1 := by
    have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * h); linarith
  have hsq2 : Real.sqrt 2 ≤ 1.5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  refine (hybrid_aux hQ hk N c (by linarith) (by linarith) hT'0 hh0).trans ?_
  set ε : ℝ := Real.exp (-(T' ^ 2 / (2 * Real.pi)) * h ^ 2) with hε
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  -- the three pieces
  have P1 : 3 * T' * (2 * (4 * (N * (Real.exp (2 * h) - 1)))) ≤ 360 * N * L := by
    have : T' * (Real.exp (2 * h) - 1) ≤ 15 * L := by
      rw [← hhT]; nlinarith only [mul_le_mul_of_nonneg_left hE hT'0.le]
    nlinarith only [mul_le_mul_of_nonneg_left this hN0]
  have P2 : 3 * T' * (2 * (4 + 5 * X + 4)) ≤ 234 * L * X * T := by
    have h1 : 5 * X + 8 ≤ 13 * X := by linarith
    have h2 := mul_le_mul hT'L h1 (by linarith) (by positivity)
    nlinarith only [h2]
  have P3 : 3 * T' * (Real.sqrt 2 * (2 * (4 * N + 5 * X + 4)) * ε) ≤ 81 * (N + X * T) := by
    have h1 : 3 * T' * (Real.sqrt 2 * (2 * (4 * N + 5 * X + 4)) * ε) =
        6 * Real.sqrt 2 * (4 * N + 5 * X + 4) * (T' * ε) := by ring
    have h2 : 0 ≤ 6 * Real.sqrt 2 * (4 * N + 5 * X + 4) := by positivity
    rw [h1]
    calc 6 * Real.sqrt 2 * (4 * N + 5 * X + 4) * (T' * ε)
        ≤ 6 * Real.sqrt 2 * (4 * N + 5 * X + 4) * 1 := mul_le_mul_of_nonneg_left hfar h2
      _ ≤ 6 * 1.5 * (4 * N + 5 * X + 4) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 81 * (N + X * T) := by
          have : X ≤ X * T := le_mul_of_one_le_right (by linarith) hT
          linarith
  have hL' : L ≤ 7 * (1 + Real.log T) := by linarith
  have htot : 3 * T' * (2 * (4 * (N * (Real.exp (2 * h) - 1) + 1) + 5 * X + 4) +
      Real.sqrt 2 * (2 * (4 * N + 5 * X + 4)) * ε) ≤ 3100 * (1 + Real.log T) * (X * T + N) := by
    have e : 3 * T' * (2 * (4 * (N * (Real.exp (2 * h) - 1) + 1) + 5 * X + 4) +
        Real.sqrt 2 * (2 * (4 * N + 5 * X + 4)) * ε) =
        3 * T' * (2 * (4 * (N * (Real.exp (2 * h) - 1)))) + 3 * T' * (2 * (4 + 5 * X + 4)) +
          3 * T' * (Real.sqrt 2 * (2 * (4 * N + 5 * X + 4)) * ε) := by ring
    rw [e]
    have hXT : 0 ≤ X * T := by positivity
    have h441 : 360 * N * L + 234 * L * X * T + 81 * (N + X * T) ≤ 441 * L * (X * T + N) := by
      have hLN : (N : ℝ) ≤ L * N := le_mul_of_one_le_left hN0 (by linarith)
      have hLXT : X * T ≤ L * (X * T) := le_mul_of_one_le_left hXT (by linarith)
      have key : 360 * N * L + 234 * L * X * T + 81 * (N + X * T) +
          (81 * (L * N - N) + 81 * (L * (X * T) - X * T) + 126 * (L * (X * T))) =
          441 * L * (X * T + N) := by ring
      have k2 : 0 ≤ 81 * (L * N - N) + 81 * (L * (X * T) - X * T) + 126 * (L * (X * T)) := by
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ L) hXT
        linarith
      linarith
    calc _ ≤ 360 * N * L + 234 * L * X * T + 81 * (N + X * T) := by linarith
      _ ≤ 441 * L * (X * T + N) := h441
      _ ≤ 441 * (7 * (1 + Real.log T)) * (X * T + N) := by gcongr
      _ ≤ 3100 * (1 + Real.log T) * (X * T + N) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hlog]) (by positivity)
  calc _ ≤ 3100 * (1 + Real.log T) * (X * T + N) * S := mul_le_mul_of_nonneg_right htot hS0
    _ = _ := by rw [hX, hS]
