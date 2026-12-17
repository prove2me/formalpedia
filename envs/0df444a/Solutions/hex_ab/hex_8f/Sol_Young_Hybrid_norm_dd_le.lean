-- Prove2me | solution 1 for Young.Hybrid.norm_dd_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:46.349563+00:00
-- url     : https://prove2.me/submissions/ac8b1aba-05ff-4714-b8ab-0bb80eb67ebe

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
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

theorem hasDerivAt_rcpow (c : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x :=
  (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simpa using hx))).hasDerivAt.comp_ofReal

/-- `|(a+1)^c - a^c| ≤ |c| a^{Re c - 1}` for `a > 0` and `Re c ≤ 1`. -/
theorem norm_rcpow_succ_sub_le (c : ℂ) (hc : c.re ≤ 1) {a : ℝ} (ha : 0 < a) :
    ‖((a + 1 : ℝ) : ℂ) ^ c - (a : ℂ) ^ c‖ ≤ ‖c‖ * a ^ (c.re - 1) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := a) (b := a + 1)
    (f := fun y : ℝ ↦ (y : ℂ) ^ c) (f' := fun y ↦ c * (y : ℂ) ^ (c - 1)) (C := ‖c‖ * a ^ (c.re - 1))
    (fun x hx ↦ (hasDerivAt_rcpow c (ha.trans_le hx.1)).hasDerivWithinAt) (fun x hx ↦ ?_)
    (a + 1) ⟨by linarith, le_rfl⟩
  · simpa using h
  · have hx0 : 0 < x := ha.trans_le hx.1
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, sub_re, one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith))
      (norm_nonneg _)



/-! ### The continuation and its growth -/













/-! ### Dirichlet `L`-functions -/





/-! ### The Riemann zeta function, through `η(s) = (1 - 2^{1-s}) ζ(s)` -/















end Young.Hybrid



open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

/-- `|n^{-s} - 2(n+1)^{-s} + (n+2)^{-s}| ≤ |s||s+1| n^{-Re s - 2}` for `n ≥ 1`, `Re s ≥ -2`. -/
theorem solution {s : ℂ} (hs : -2 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖dd s n‖ ≤ ‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set h : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)
  set h' : ℝ → ℂ := fun x ↦ -s * ((x : ℂ) ^ (-s - 1) - ((x + 1 : ℝ) : ℂ) ^ (-s - 1))
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt h (h' x) x := by
    intro x hx
    have h1 := hasDerivAt_rcpow (-s) hx
    have h2 := (hasDerivAt_rcpow (-s) (x := x + 1) (by linarith)).scomp x
      ((hasDerivAt_id' x).add_const 1)
    have := h1.sub h2
    convert this using 1
    all_goals try (with_reducible_and_instances rfl)
    · ext y; simp [h]
    · simp only [h', one_smul]; ring
  have hM := norm_image_sub_le_of_norm_deriv_le_segment' (a := n) (b := n + 1) (f := h) (f' := h')
    (C := ‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2))
    (fun x hx ↦ (hd x (hn0.trans_le hx.1)).hasDerivWithinAt) (fun x hx ↦ ?_) (n + 1)
    ⟨by linarith, le_rfl⟩
  · have e : dd s n = -(h ((n : ℝ) + 1) - h n) := by
      simp only [dd, npow, h]
      push_cast
      ring_nf
    rw [e, norm_neg]
    simpa using hM
  · have hx0 : 0 < x := hn0.trans_le hx.1
    simp only [h', norm_mul, norm_neg]
    have hb := norm_rcpow_succ_sub_le (-s - 1) (by simp; linarith) hx0
    rw [norm_sub_rev] at hb
    have e1 : ‖-s - 1‖ = ‖s + 1‖ := by rw [← norm_neg]; ring_nf
    have e2 : (-s - 1).re - 1 = -s.re - 2 := by simp; ring
    rw [e1, e2] at hb
    have hx' : x ^ (-s.re - 2) ≤ (n : ℝ) ^ (-s.re - 2) :=
      Real.rpow_le_rpow_of_nonpos hn0 hx.1 (by linarith)
    calc ‖s‖ * ‖(x : ℂ) ^ (-s - 1) - ((x + 1 : ℝ) : ℂ) ^ (-s - 1)‖
        ≤ ‖s‖ * (‖s + 1‖ * x ^ (-s.re - 2)) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ ≤ ‖s‖ * (‖s + 1‖ * (n : ℝ) ^ (-s.re - 2)) := by gcongr
      _ = _ := by ring
