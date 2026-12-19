-- Prove2me | solution 1 for ProperEqExtensive.Sec4.lemma_4_6_window
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:26:36.934523+00:00
-- url     : https://prove2.me/submissions/6e0d283a-6d82-4c71-bb26-04b5902970cc

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_6_window' (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (x lσ ls ls' : ℝ)
    (h1 : x ≤ N * lσ) (h2 : lσ ≤ x) (hS : lσ / (2 * N * d) < ls) (h3 : ls ≤ lσ)
    (h4 : ls / 2 ≤ ls') (h5 : ls' ≤ 2 * ls) :
    x / (4 * (N : ℝ) ^ 2 * d) ≤ ls' ∧ ls' ≤ 2 * x := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨?_, by linarith⟩
  -- x / (4 N² d) ≤ lσ / (4 N d) = (lσ / (2 N d)) / 2 < ls / 2 ≤ ls'
  have hpos : (0 : ℝ) < 4 * (N : ℝ) ^ 2 * d := by positivity
  have e1 : x / (4 * (N : ℝ) ^ 2 * d) ≤ (N * lσ) / (4 * (N : ℝ) ^ 2 * d) :=
    div_le_div_of_nonneg_right h1 hpos.le
  have e2 : (N * lσ) / (4 * (N : ℝ) ^ 2 * d) = (lσ / (2 * N * d)) / 2 := by
    field_simp; ring
  linarith

end ProperEqExtensive.Sec4

theorem solution (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (x lσ ls ls' : ℝ)
    (h1 : x ≤ N * lσ) (h2 : lσ ≤ x) (hS : lσ / (2 * N * d) < ls) (h3 : ls ≤ lσ)
    (h4 : ls / 2 ≤ ls') (h5 : ls' ≤ 2 * ls) :
    x / (4 * (N : ℝ) ^ 2 * d) ≤ ls' ∧ ls' ≤ 2 * x :=
  ProperEqExtensive.Sec4.lemma_4_6_window' N d hN hd x lσ ls ls' h1 h2 hS h3 h4 h5
