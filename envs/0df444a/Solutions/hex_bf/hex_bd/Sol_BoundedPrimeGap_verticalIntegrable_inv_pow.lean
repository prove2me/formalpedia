-- Prove2me | solution 1 for BoundedPrimeGap.verticalIntegrable_inv_pow
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-16T10:39:38.519436+00:00
-- url     : https://prove2.me/submissions/8d46dcf7-e0ab-48b5-8434-0704d38c9535

import Mathlib
import Definitions.hex_71.hex_6d.Def_ZhangMellinKernel_v1

open Filter Topology Set MeasureTheory Complex Real Asymptotics
open scoped Interval BigOperators
set_option autoImplicit false
set_option maxRecDepth 10000
open BoundedPrimeGap

/-- Vertical integrability of the high-order kernel 1/s^(m+1) on the line Re s = c.
    Here m ≥ 1 so the exponent m+1 > 2 gives decay faster than 1/y^2. -/

theorem solution (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c) :
    Complex.VerticalIntegrable (fun s : ℂ => 1 / s ^ (m + 1)) c := by
  rw [Complex.VerticalIntegrable]
  have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    linarith
  have hm1' : (Module.finrank ℝ ℝ : ℝ) < (m : ℝ) + 1 := by simpa using hm1
  have hg0 : Integrable (fun y : ℝ => ((1 : ℝ) + y ^ 2) ^ (-((m : ℝ) + 1) / 2)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := (m : ℝ) + 1) hm1')
  let δ : ℝ := min 1 (c ^ 2)
  have hδpos : 0 < δ := by dsimp [δ]; exact lt_min zero_lt_one (sq_pos_of_pos hc)
  have hg : Integrable (fun y : ℝ => δ ^ (-((m : ℝ) + 1) / 2) *
      ((1 : ℝ) + y ^ 2) ^ (-((m : ℝ) + 1) / 2)) := hg0.const_mul _
  refine hg.mono' ?_ ?_
  · measurability
  · filter_upwards [] with y
    have hcsq : δ ≤ c ^ 2 := by dsimp [δ]; exact min_le_right _ _
    have hδone : δ ≤ 1 := by dsimp [δ]; exact min_le_left _ _
    have hy2nonneg : 0 ≤ y ^ 2 := sq_nonneg y
    have hδy : δ * y ^ 2 ≤ y ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hδone hy2nonneg
    have hbase : δ * (1 + y ^ 2) ≤ c ^ 2 + y ^ 2 := by
      nlinarith
    have hbasepos : 0 < δ * (1 + y ^ 2) := by positivity
    let z : ℂ := (c : ℂ) + (y : ℂ) * I
    have hzcomplex : z ≠ 0 := by
      intro hz0
      have hre := congrArg Complex.re hz0
      dsimp [z] at hre
      simp at hre
      linarith
    have hnormsq : ‖z‖ ^ 2 = c ^ 2 + y ^ 2 := by
      dsimp [z]
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply]
      ring
    have hc2y2pos : 0 < c ^ 2 + y ^ 2 := by nlinarith [sq_pos_of_pos hc, sq_nonneg y]
    have hnormpow : ‖z‖ ^ (m + 1) = (c ^ 2 + y ^ 2) ^ (((m : ℝ) + 1) / 2) := by
      have hsqrt : ‖z‖ = Real.sqrt (c ^ 2 + y ^ 2) := by
        calc
          ‖z‖ = |‖z‖| := (abs_of_nonneg (norm_nonneg z)).symm
          _ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq_eq_abs ‖z‖).symm
          _ = Real.sqrt (c ^ 2 + y ^ 2) := by rw [hnormsq]
      rw [hsqrt, Real.sqrt_eq_rpow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hc2y2pos)]
      congr 1
      push_cast
      ring
    have hexpneg : -((m : ℝ) + 1) / 2 ≤ 0 := by linarith
    calc
      ‖1 / ((c : ℂ) + (y : ℂ) * I) ^ (m + 1)‖
          = 1 / ‖z‖ ^ (m + 1) := by
              dsimp [z]
              rw [norm_div, norm_one, norm_pow]
      _ = 1 / (c ^ 2 + y ^ 2) ^ (((m : ℝ) + 1) / 2) := by rw [hnormpow]
      _ = (c ^ 2 + y ^ 2) ^ (-((m : ℝ) + 1) / 2) := by
              rw [one_div, ← Real.rpow_neg (le_of_lt hc2y2pos)]
              congr 1
              ring
      _ ≤ (δ * (1 + y ^ 2)) ^ (-((m : ℝ) + 1) / 2) := by
              exact Real.rpow_le_rpow_of_nonpos hbasepos hbase hexpneg
      _ = δ ^ (-((m : ℝ) + 1) / 2) * ((1 : ℝ) + y ^ 2) ^ (-((m : ℝ) + 1) / 2) := by
              rw [Real.mul_rpow (le_of_lt hδpos) (by positivity : 0 ≤ 1 + y ^ 2)]
