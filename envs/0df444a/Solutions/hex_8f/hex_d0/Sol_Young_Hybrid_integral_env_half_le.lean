-- Prove2me | solution 1 for Young.Hybrid.integral_env_half_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:21.555106+00:00
-- url     : https://prove2.me/submissions/81c22e02-12eb-4460-8e51-8044736f976d

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Mathlib

/-!
# Averaging a block-bounded function against a decaying envelope (blueprint, Prop. 5.5 Step 8)

If `G ≥ 0` is continuous and `∫_a^{a+s} G ≤ D` for every `a`, then
`∫ G(t) (1 + |t|/s)^{-2} dt ≤ 4D` (`integral_env_le`). In `S_∞` this is what turns the separation
frequency `τ` into the gain `T/U`: the `τ`-average of `w(|t − τ|/T)` is `≪ (T/U)(1 + |t|/U)^{-2}`.
-/

open Finset MeasureTheory Filter Topology

namespace Young.Hybrid





theorem continuous_envW {s : ℝ} (hs : 0 < s) : Continuous (envW s) := by
  unfold envW
  refine Continuous.inv₀ (by fun_prop) fun t ↦ by positivity



theorem envW_le_of_le {s : ℝ} (hs : 0 < s) {t : ℝ} {j : ℕ} (ht : (j : ℝ) * s ≤ t) :
    envW s t ≤ ((1 + (j : ℝ)) ^ 2)⁻¹ := by
  unfold envW
  have hj : (j : ℝ) ≤ |t| / s := by
    rw [le_div_iff₀ hs]
    exact ht.trans (le_abs_self t)
  gcongr

theorem sum_range_inv_sq_le (n : ℕ) :
    ∑ j ∈ range n, ((1 + (j : ℝ)) ^ 2)⁻¹ ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (n + 1)
  have e : Ioo 0 (n + 1) = Ico 1 (n + 1) := by ext i; simp only [mem_Ioo, mem_Ico]; omega
  rw [e, sum_Ico_eq_sum_range] at h
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, zero_add,
    div_one] at h
  exact h











end Young.Hybrid



open Finset MeasureTheory Filter Topology
open Young
open Young.Hybrid

/-- One side: `∫_0^{ns} G e ≤ 2D`. -/
theorem solution {G : ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ t, 0 ≤ G t) {s D : ℝ}
    (hs : 0 < s) (hblock : ∀ a, ∫ t in a..a + s, G t ≤ D) (n : ℕ) :
    ∫ t in (0 : ℝ)..n * s, G t * envW s t ≤ 2 * D := by
  have hD : 0 ≤ D :=
    (intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hG0 t).trans (hblock 0)
  have hc : Continuous fun t ↦ G t * envW s t := hG.mul (continuous_envW hs)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := fun t ↦ G t * envW s t)
    (μ := volume) (a := fun j : ℕ ↦ (j : ℝ) * s) (n := n) fun j _ ↦ hc.intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_mul] at hsum
  rw [← hsum]
  have hj : ∀ j : ℕ, ∫ t in (j : ℝ) * s..((j + 1 : ℕ) : ℝ) * s, G t * envW s t ≤
      ((1 + (j : ℝ)) ^ 2)⁻¹ * D := by
    intro j
    have e : ((j + 1 : ℕ) : ℝ) * s = (j : ℝ) * s + s := by push_cast; ring
    rw [e]
    calc ∫ t in (j : ℝ) * s..(j : ℝ) * s + s, G t * envW s t
        ≤ ∫ t in (j : ℝ) * s..(j : ℝ) * s + s, G t * ((1 + (j : ℝ)) ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
            ((hG.mul continuous_const).intervalIntegrable _ _) fun t ht ↦
              mul_le_mul_of_nonneg_left (envW_le_of_le hs ht.1) (hG0 t)
      _ = (∫ t in (j : ℝ) * s..(j : ℝ) * s + s, G t) * ((1 + (j : ℝ)) ^ 2)⁻¹ :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ D * ((1 + (j : ℝ)) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (hblock _) (by positivity)
      _ = _ := mul_comm _ _
  calc ∑ j ∈ range n, ∫ t in (j : ℝ) * s..((j + 1 : ℕ) : ℝ) * s, G t * envW s t
      ≤ ∑ j ∈ range n, ((1 + (j : ℝ)) ^ 2)⁻¹ * D := sum_le_sum fun j _ ↦ hj j
    _ = (∑ j ∈ range n, ((1 + (j : ℝ)) ^ 2)⁻¹) * D := by rw [sum_mul]
    _ ≤ 2 * D := mul_le_mul_of_nonneg_right (sum_range_inv_sq_le n) hD
