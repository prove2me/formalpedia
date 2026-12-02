-- Prove2me | solution 1 for NodeStableProj.Main.app_C_size_estimate_order
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:12:29.210161+00:00
-- url     : https://prove2.me/submissions/5972ccd8-1ebb-4cbe-9630-8efaa45f61b1

import Mathlib
import Definitions.hex_28.hex_ed.Def_NodeStableProj_Main_SizeEstimate

open MeasureTheory

theorem solution : ¬ (∃ C : ℝ, ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      (2 * NodeStableProj.Main.sizeB (ε / 2) (δ / 2) : ℝ) ≤ C * (Real.log (1 / δ) / ε)) := by
  rintro ⟨C, hC⟩
  have hk : (0:ℝ) < |C| + 1 := by positivity
  have hδ0 : 0 < Real.exp (-(1 / (|C| + 1))) := Real.exp_pos _
  have hδ1 : Real.exp (-(1 / (|C| + 1))) < 1 := by
    rw [Real.exp_lt_one_iff]; have : 0 < 1 / (|C|+1) := by positivity
    linarith
  have h := hC (1/2) (Real.exp (-(1 / (|C| + 1)))) (by norm_num) (by norm_num) hδ0 hδ1
  have hlog : Real.log (1 / Real.exp (-(1 / (|C| + 1)))) = 1 / (|C| + 1) := by
    rw [one_div, ← Real.exp_neg, Real.log_exp]; ring
  rw [hlog] at h
  have hB : (1:ℝ) ≤ (NodeStableProj.Main.sizeB (1/2/2) (Real.exp (-(1 / (|C| + 1))) / 2) : ℝ) := by
    unfold NodeStableProj.Main.sizeB
    have : (1:ℝ) ≤ ((⌈(1 / (1/2/2:ℝ)) * Real.log (4 / (Real.exp (-(1 / (|C| + 1))) / 2))⌉₊ : ℕ) : ℝ) := by
      have hpos : 0 < (1 / (1/2/2:ℝ)) * Real.log (4 / (Real.exp (-(1 / (|C| + 1))) / 2)) := by
        apply mul_pos (by norm_num)
        apply Real.log_pos
        rw [lt_div_iff₀ (by positivity)]
        have : Real.exp (-(1 / (|C| + 1))) < 1 := hδ1
        linarith
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    exact this
  have hr : C * (1 / (|C| + 1) / (1/2)) < 2 := by
    have : C * (1 / (|C| + 1) / (1/2)) = 2 * (C / (|C| + 1)) := by field_simp
    rw [this]
    have : C / (|C| + 1) < 1 := by
      rw [div_lt_one hk]; exact lt_of_le_of_lt (le_abs_self C) (by linarith)
    linarith
  linarith
