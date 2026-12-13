-- Prove2me | solution 1 for MindUploadingTheory.MUT_write_deadline_barrier
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:26:23.150835+00:00
-- url     : https://prove2.me/submissions/f5e96315-9433-4e10-9b86-366ded5406a2

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_84.hex_68.Def_MUT_MemoryBarrierTradeoff

open MindUploadingTheory

theorem solution (a tau u q E W : ℝ)
    (ha : 0 < a) (htau : 0 < tau) (hu : 0 < u)
    (hq0 : 0 < q) (hq1 : q < 1) :
    MUT_writeFailure a tau u E W ≤ q ↔
      E ≤ W + a * Real.log (u / (tau * (-Real.log q))) := by
  have hL : 0 < -Real.log q := by
    have : Real.log q < 0 := Real.log_neg hq0 hq1
    linarith
  set L := -Real.log q with hLdef
  unfold MUT_writeFailure MUT_escapeRate
  have hy : 0 < Real.exp (-(E - W) / a) / tau * u := by positivity
  have step1 : Real.exp (-(Real.exp (-(E - W) / a) / tau * u)) ≤ q ↔ L ≤ Real.exp (-(E - W) / a) / tau * u := by
    constructor
    · intro h
      have := Real.log_le_log (Real.exp_pos _) h
      rw [Real.log_exp] at this
      rw [hLdef]; linarith
    · intro h
      have h2 : -(Real.exp (-(E - W) / a) / tau * u) ≤ Real.log q := by rw [hLdef] at h; linarith
      exact (Real.le_log_iff_exp_le hq0).mp h2
  rw [step1]
  have step2 : L ≤ Real.exp (-(E - W) / a) / tau * u ↔ L * tau / u ≤ Real.exp (-(E - W) / a) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ htau, div_le_iff₀ hu]
  rw [step2]
  have hlhs : 0 < L * tau / u := by positivity
  rw [← Real.log_le_log_iff hlhs (Real.exp_pos _), Real.log_exp]
  have : Real.log (u / (tau * L)) = - Real.log (L * tau / u) := by
    rw [← Real.log_inv]; congr 1; field_simp
  rw [this, le_div_iff₀ ha]
  constructor <;> intro h <;> nlinarith [h]

