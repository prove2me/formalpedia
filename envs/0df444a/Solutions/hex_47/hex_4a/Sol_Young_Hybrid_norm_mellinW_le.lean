-- Prove2me | solution 1 for Young.Hybrid.norm_mellinW_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:52:05.920787+00:00
-- url     : https://prove2.me/submissions/863bfc7b-69f6-4aa3-925e-6a3c8d248205

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_65.hex_c4.Thm_Young_Hybrid_continuous_wDer
import Theorems.hex_03.hex_a9.Thm_Young_Hybrid_mellinI_succ
import Theorems.hex_d8.hex_1c.Thm_Young_Hybrid_mellinW_eq
import Theorems.hex_23.hex_99.Thm_Young_Hybrid_norm_le_norm_add_nat
import Mathlib

/-!
# The Mellin step of Proposition 5.3 (blueprint, stage 7)

For the smooth weight `w` (supported in `(1/4, 2)`), a Dirichlet series `Z(s) = Σ aₙ n^{-s}` with a
simple pole at `s = 1` (`Z = E/(s-1) + F` with `E`, `F` holomorphic on `Re s > 0`) and polynomial
growth on vertical lines, `mellin_shift` gives, for `X > 0` and `0 < ε < 1`,
`Σ aₙ w(n/X) = w̃(1) X E(1) + (1/2π) ∫ w̃(ε + it) X^{ε+it} Z(ε + it) dt`.

The ingredients are the decay `w̃(σ + it) ≪ (1 + |t|)^{-3}` (three integrations by parts,
`norm_mellinW_le`), Mellin inversion on `Re s = 2`, the interchange of sum and integral, and the
contour shift of stage 6. `mellin_shift_zCont` specialises it to `Z_{c,d}` of Lemma 5.1.
-/

open MeasureTheory Set Complex Filter Topology intervalIntegral

namespace Young.Hybrid

























theorem mellinW_eq_three (w : YWeight) {s : ℂ} (hs : 0 < s.re) :
    mellinW w s = -(1 / (s * (s + 1) * (s + 2))) * mellinI w 3 s := by
  have h0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have h1 : s + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have h2 : s + 2 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  rw [mellinW_eq, mellinI_succ w 0 (by simpa using h0), mellinI_succ w 1 (by simpa using h1),
    mellinI_succ w 2 (by simpa using h2)]
  push_cast
  rw [add_zero]
  field_simp

theorem exists_bound_mellinI_three (w : YWeight) :
    ∃ K, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → ‖mellinI w 3 s‖ ≤ K := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_wDer w 3).continuousOn (s := Icc (1 / 8 : ℝ) 4)
  refine ⟨(4 : ℝ) ^ (4 : ℝ) * B * |4 - 1 / 8|, fun s hs0 hs2 ↦ ?_⟩
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
  rw [uIoc_of_le (by norm_num)] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hxI : x ∈ Icc (1 / 8 : ℝ) 4 := ⟨hx.1.le, hx.2⟩
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (s + ((3 : ℕ) : ℂ) - 1).re = s.re + 2 := by simp; ring
  rw [hre]
  have h1 : x ^ (s.re + 2) ≤ (4 : ℝ) ^ (4 : ℝ) :=
    (Real.rpow_le_rpow hx0.le hx.2 (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  exact mul_le_mul h1 (hB x hxI) (norm_nonneg _) (by positivity)



































end Young.Hybrid



open MeasureTheory Set Complex Filter Topology intervalIntegral
open Young
open Young.Hybrid

/-- Decay of the Mellin transform: `|w̃(σ + it)| (1 + |t|)³ ≤ K` for `ε ≤ σ ≤ 2`. -/
theorem solution (w : YWeight) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ s : ℂ, ε ≤ s.re → s.re ≤ 2 → ‖mellinW w s‖ * (1 + |s.im|) ^ 3 ≤ K := by
  obtain ⟨K₀, hK₀⟩ := exists_bound_mellinI_three w
  refine ⟨(1 / ε + 1) ^ 3 * K₀, fun s hs1 hs2 ↦ ?_⟩
  have hs0 : 0 < s.re := by linarith
  have hn : 0 < ‖s‖ := lt_of_lt_of_le hs0 (re_le_norm s)
  have hA : ‖mellinW w s‖ * ‖s‖ ^ 3 ≤ K₀ := by
    have hprod : ‖s‖ ^ 3 ≤ ‖s * (s + 1) * (s + 2)‖ := by
      rw [norm_mul, norm_mul, pow_three, ← mul_assoc]
      have e1 := norm_le_norm_add_nat hs0.le 1
      have e2 := norm_le_norm_add_nat hs0.le 2
      push_cast at e1 e2
      exact mul_le_mul (mul_le_mul_of_nonneg_left e1 (norm_nonneg _)) e2 (norm_nonneg _)
        (by positivity)
    have hpos : 0 < ‖s * (s + 1) * (s + 2)‖ := lt_of_lt_of_le (by positivity) hprod
    calc ‖mellinW w s‖ * ‖s‖ ^ 3 ≤ ‖mellinW w s‖ * ‖s * (s + 1) * (s + 2)‖ :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖mellinI w 3 s‖ := by
          rw [mellinW_eq_three w hs0, norm_mul, norm_neg, norm_div, norm_one]
          field_simp
      _ ≤ K₀ := hK₀ s hs0.le hs2
  have hB : 1 + |s.im| ≤ (1 / ε + 1) * ‖s‖ := by
    have h1 : 1 ≤ ‖s‖ / ε := by rw [le_div_iff₀ hε]; linarith [re_le_norm s]
    have h2 := abs_im_le_norm s
    have : (1 / ε + 1) * ‖s‖ = ‖s‖ / ε + ‖s‖ := by field_simp
    linarith
  calc ‖mellinW w s‖ * (1 + |s.im|) ^ 3 ≤ ‖mellinW w s‖ * ((1 / ε + 1) * ‖s‖) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB 3) (norm_nonneg _)
    _ = (1 / ε + 1) ^ 3 * (‖mellinW w s‖ * ‖s‖ ^ 3) := by ring
    _ ≤ (1 / ε + 1) ^ 3 * K₀ := mul_le_mul_of_nonneg_left hA (by positivity)
