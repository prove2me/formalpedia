-- Prove2me | solution 1 for TestableSanitization.Robust.eq_8
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T09:17:53.369052+00:00
-- url     : https://prove2.me/submissions/f614a698-ca49-40c1-b0bd-cb7fb3a018cc

import Mathlib
import Definitions.hex_79.hex_33.Def_TestableSanitization_Robust_Params

set_option autoImplicit false
open TestableSanitization.Robust

theorem solution (d : ℕ) (hd : 1 ≤ d) (α r : ℝ) (hα : 1 < α) (hr : 0 < r) :
    (α * r / sParam d (α * r) r) ^ d ≤ Real.exp 32 * (1 + 1 / (α ^ 2 - 1)) ^ d := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set w := Real.sqrt d with hw
  have hw0 : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hw2 : w ^ 2 = d := Real.sq_sqrt (by linarith)
  set u := α ^ 2 - 1 with hu
  have hu0 : 0 < u := by nlinarith
  set S := Real.sqrt (u + 16 / d) with hS
  have hS2 : S ^ 2 = u + 16 / d := Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hd16 : 16 / (d : ℝ) = (4 / w) ^ 2 := by rw [div_pow, hw2]; norm_num
  have hSgt : 4 / w < S := by
    have : (4 / w) ^ 2 < S ^ 2 := by rw [hS2, ← hd16]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hS0 this
  have hsP : sParam d (α * r) r = r * (S - 4 / w) := by
    unfold sParam
    have : (α * r) ^ 2 - r ^ 2 + 16 * r ^ 2 / d = r ^ 2 * (u + 16 / d) := by rw [hu]; ring
    rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, ← hS, ← hw]; ring
  set R := (S + 4 / w) / α with hR
  have hR0 : 0 < R := by
    rw [hR]; apply div_pos _ (by linarith); positivity
  have hprod : (S - 4 / w) * (S + 4 / w) = u := by
    have : (S - 4 / w) * (S + 4 / w) = S ^ 2 - (4 / w) ^ 2 := by ring
    rw [this, hS2, hd16]; ring
  have hbase : α * r / sParam d (α * r) r = (1 + 1 / (α ^ 2 - 1)) * R := by
    rw [hsP, ← hu, hR]
    have hu' : u ≠ 0 := hu0.ne'
    have h2 : (1 + 1 / u) = α ^ 2 / u := by field_simp; rw [hu]; ring
    rw [h2]
    have hA : 0 < S - 4 / w := by linarith
    have hB : 0 < S + 4 / w := by positivity
    have hα0 : α ≠ 0 := by linarith
    have hC : -4 + S * w ≠ 0 := by
      have h := hA
      rw [sub_pos, div_lt_iff₀ hw0] at h
      linarith
    rw [div_mul_div_comm, eq_div_iff (by positivity), ← hprod]
    field_simp
    ring_nf
    rw [show (S * w * (-4 + S * w)⁻¹ - (-4 + S * w)⁻¹ * 4 : ℝ) = (-4 + S * w) * (-4 + S * w)⁻¹ by
      ring, mul_inv_cancel₀ hC]
  rw [hbase, mul_pow, mul_comm (Real.exp 32)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- R^d ≤ exp 32
  have hSle : S ≤ α + (16 / d - 1) / (2 * α) := by
    have hpos : 0 ≤ α + (16 / d - 1) / (2 * α) := by
      have : 0 ≤ 16 / (d : ℝ) := by positivity
      have : -1 / (2 * α) ≥ -1 / 2 := by
        rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      have e : (16 / d - 1) / (2 * α) = 16 / d / (2 * α) + (-1) / (2 * α) := by ring
      rw [e]; have : 0 ≤ 16 / (d : ℝ) / (2 * α) := by positivity
      linarith
    apply Real.sqrt_le_iff.mpr ⟨hpos, ?_⟩
    have e : (α + (16 / d - 1) / (2 * α)) ^ 2 = α ^ 2 + (16 / d - 1) + ((16 / d - 1) / (2 * α)) ^ 2 := by
      field_simp; ring
    rw [e, hu]; nlinarith [sq_nonneg ((16 / (d : ℝ) - 1) / (2 * α))]
  have hdR1 : (d : ℝ) * (R - 1) ≤ 16 := by
    have : R - 1 ≤ ((16 / d - 1) / (2 * α) + 4 / w) / α := by
      rw [hR, div_sub_one (by linarith)]
      apply div_le_div_of_nonneg_right _ (by linarith); linarith
    have hd0 : (0 : ℝ) < d := by linarith
    calc (d : ℝ) * (R - 1) ≤ d * (((16 / d - 1) / (2 * α) + 4 / w) / α) :=
          mul_le_mul_of_nonneg_left this hd0.le
      _ = 8 / α ^ 2 + (4 * (w / α) - (w / α) ^ 2 / 2) := by
          rw [← hw2]; field_simp; ring
      _ ≤ 8 + 8 := by
          have : 8 / α ^ 2 ≤ 8 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          nlinarith [sq_nonneg (w / α - 4)]
      _ ≤ 16 := by norm_num
  calc R ^ d ≤ (Real.exp (R - 1)) ^ d := by
        gcongr
        linarith [Real.add_one_le_exp (R - 1)]
    _ = Real.exp (d * (R - 1)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 32 := Real.exp_le_exp.mpr (by linarith)
