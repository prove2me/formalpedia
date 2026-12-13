-- Prove2me | solution 1 for MindUploadingTheory.MUT_passive_retention_barrier
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:26:22.688536+00:00
-- url     : https://prove2.me/submissions/560792be-b6ac-480e-a234-026ad13191a7

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_84.hex_68.Def_MUT_MemoryBarrierTradeoff

open MindUploadingTheory

theorem solution (a tau T p E : ℝ)
    (ha : 0 < a) (htau : 0 < tau) (hT : 0 < T)
    (hp0 : 0 < p) (hp1 : p < 1) :
    MUT_firstEscape a tau E T ≤ p ↔
      a * Real.log (T / (tau * (-Real.log (1 - p)))) ≤ E := by
  have hL : 0 < -Real.log (1 - p) := by
    have : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  set L := -Real.log (1 - p) with hLdef
  have h1p : 0 < 1 - p := by linarith
  unfold MUT_firstEscape MUT_escapeRate
  have hx : 0 < Real.exp (-E / a) / tau * T := by positivity
  -- 1 - exp(-x) ≤ p ↔ x ≤ L
  have step1 : 1 - Real.exp (-(Real.exp (-E / a) / tau * T)) ≤ p ↔ Real.exp (-E / a) / tau * T ≤ L := by
    constructor
    · intro h
      have h2 : 1 - p ≤ Real.exp (-(Real.exp (-E / a) / tau * T)) := by linarith
      have := Real.log_le_log h1p h2
      rw [Real.log_exp] at this
      rw [hLdef]; linarith
    · intro h
      have h2 : Real.log (1 - p) ≤ -(Real.exp (-E / a) / tau * T) := by rw [hLdef] at h; linarith
      have := (Real.log_le_iff_le_exp h1p).mp h2
      linarith
  rw [step1]
  have step2 : Real.exp (-E / a) / tau * T ≤ L ↔ Real.exp (-E / a) ≤ L * tau / T := by
    rw [le_div_iff₀ hT, div_mul_eq_mul_div, div_le_iff₀ htau]
  rw [step2]
  have hrhs : 0 < L * tau / T := by positivity
  rw [← Real.log_le_log_iff (Real.exp_pos _) hrhs, Real.log_exp]
  have : Real.log (T / (tau * L)) = - Real.log (L * tau / T) := by
    rw [← Real.log_inv]; congr 1; field_simp
  rw [this]
  rw [div_le_iff₀ ha]
  constructor <;> intro h <;> nlinarith [h]

