-- Prove2me | solution 1 for Helfgott.cor_7_1_3_zeta_T0_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T07:53:35.482808+00:00
-- url     : https://prove2.me/submissions/16ac2203-fc2e-407d-8965-444e9b245ede

import Mathlib

open Real

theorem solution {δ : ℝ} (hδ : |δ| ≤ (1200000 : ℝ)) :
    max (10 * π * |δ|) 50 ≤ (1e8 : ℝ) := by
  have ha : (0 : ℝ) ≤ |δ| := abs_nonneg δ
  have hpi : π < 3.1416 := Real.pi_lt_d4
  have h1 : 10 * π * |δ| ≤ 1e8 := by nlinarith [hpi, ha, hδ]
  exact max_le h1 (by norm_num)
