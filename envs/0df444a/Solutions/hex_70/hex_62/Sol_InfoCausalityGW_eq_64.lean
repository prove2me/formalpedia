-- Prove2me | solution 1 for InfoCausalityGW.eq_64
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:04:30.639354+00:00
-- url     : https://prove2.me/submissions/ca9d3638-05c5-444c-b993-4a6a34c570b3

import Mathlib
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples
import Theorems.hex_73.hex_8b.Thm_InfoCausalityGW_theorem_3
import Theorems.hex_62.hex_6d.Thm_InfoCausalityGW_proposition_3

open InfoCausalityGW
open scoped BigOperators
open Classical

/-- **Eq. (64)** (arXiv:2610.06604v1, p. 11): for `0 < λ ≤ 21 − 12√3`, `P_λ ∈ IC_∞(3,2) \ Q_c(3,2)`
(any number of copies, every database length, every protocol). -/
theorem solution (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 21 - 12 * Real.sqrt 3) :
    (∀ n : ℕ, InIC n (Plam lam)) ∧ Plam lam ∉ QuantumCommuting := by 
  have hs3 : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [show (1.7 : ℝ) = Real.sqrt (1.7 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hle1 : lam ≤ 1 := by linarith
  refine ⟨(InfoCausalityGW.theorem_3 (Plam lam)
    (InfoCausalityGW.proposition_3.2 lam h0.le h1)).2, ?_⟩
  exact InfoCausalityGW.proposition_3.1 lam h0 hle1
