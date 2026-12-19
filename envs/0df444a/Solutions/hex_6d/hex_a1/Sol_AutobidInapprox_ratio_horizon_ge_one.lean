-- Prove2me | solution 1 for AutobidInapprox.ratio_horizon_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:29:14.472364+00:00
-- url     : https://prove2.me/submissions/e8e180c1-138a-4204-91e4-8626fb3abf8b

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_02.hex_b7.Thm_AutobidInapprox_seq_ros_cumulative
import Theorems.hex_48.hex_0a.Thm_AutobidInapprox_ratio_ge_iff

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsSecondPriceSeq T 0 m x) (i : N)
    (hP : 0 < I.cumPayment m x i T) : 1 ≤ I.ratio m x i T := by
  obtain ⟨hT, _, hR⟩ := h
  have hc := (seq_ros_cumulative I T hT 0 m x i).1 (hR i)
  have := (ratio_ge_iff I m x i T 0 le_rfl hP).2 (by simpa using hc)
  simpa using this
