-- Prove2me | solution 1 for InfoCausalityTLM.eq_11_12
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T10:17:36.332591+00:00
-- url     : https://prove2.me/submissions/df2666df-2816-4aaa-be0f-255b8dcc7092

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box
import Definitions.hex_ae.hex_e0.Def_InfoCausalityTLM_Protocol
import Definitions.hex_5c.hex_97.Def_InfoCausalityTLM_BoxP9

open InfoCausalityTLM

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem solution :
    (∀ (P : Behaviour) (x0 x1 y m b : Fin 2),
      ∑ a, vanDamChannel x0 x1 a m * P a b (x0 + x1) y = P (m + x0) b (x0 + x1) y) ∧
    gicLHS P9 0 vanDamChannel = 1 / 4 * Real.logb 2 5 + 3 / 10 * Real.logb 2 3 ∧
    gicRHS P9 0 vanDamChannel = 1 ∧
    1 < 1 / 4 * Real.logb 2 5 + 3 / 10 * Real.logb 2 3 ∧
    ¬ ParityGIC P9 := by
  have lg : ∀ i j k : ℤ, Real.logb 2 ((3 : ℝ) ^ i * 5 ^ j * 2 ^ k) =
      i * Real.logb 2 3 + j * Real.logb 2 5 + k := by
    intro i j k
    have h2 : Real.log 2 ≠ 0 := by positivity
    simp only [Real.logb]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_zpow, Real.log_zpow]
    field_simp
  have f1 : Real.logb 2 (1 / 2) = -1 := by
    have := lg 0 0 (-1); norm_num at this; linarith
  have f2 : Real.logb 2 (1 / 8) = -3 := by
    have := lg 0 0 (-3); norm_num at this; linarith
  have f3 : Real.logb 2 (3 / 8) = Real.logb 2 3 - 3 := by
    have := lg 1 0 (-3); norm_num at this; linarith
  have f4 : Real.logb 2 (1 / 40) = -3 - Real.logb 2 5 := by
    have := lg 0 (-1) (-3); norm_num at this; linarith
  have f5 : Real.logb 2 (1 / 10) = -1 - Real.logb 2 5 := by
    have := lg 0 (-1) (-1); norm_num at this; linarith
  have f6 : Real.logb 2 (1 / 4) = -2 := by
    have := lg 0 0 (-2); norm_num at this; linarith
  have f7 : Real.logb 2 (1 / 5) = - Real.logb 2 5 := by
    have := lg 0 (-1) 0; norm_num at this; linarith
  have f8 : Real.logb 2 (1 / 20) = -2 - Real.logb 2 5 := by
    have := lg 0 (-1) (-2); norm_num at this; linarith
  have f9 : Real.logb 2 (3 / 40) = Real.logb 2 3 - 3 - Real.logb 2 5 := by
    have := lg 1 (-1) (-3); norm_num at this; linarith
  have hL : gicLHS P9 0 vanDamChannel = 1 / 4 * Real.logb 2 5 + 3 / 10 * Real.logb 2 3 := by
    simp [gicLHS, mutualInfo, condMutualInfo, FuchsVdGraaf.entropy, protocolLaw, inputLaw,
      vanDamChannel, P9, sgn, Fin.sum_univ_two, Fintype.sum_prod_type]
    norm_num
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9]
    ring
  have hR : gicRHS P9 0 vanDamChannel = 1 := by
    simp [gicRHS, mutualInfo, FuchsVdGraaf.entropy, inputLaw, vanDamChannel, P9, margA, sgn,
      Fin.sum_univ_two, Fintype.sum_prod_type]
    norm_num
    simp only [f1]
    norm_num
  have b5 : 23 / 10 < Real.logb 2 5 := by
    have h := Real.log_lt_log (by positivity) (show (2 : ℝ) ^ 23 < 5 ^ 10 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    rw [Real.logb, lt_div_iff₀ (Real.log_pos (by norm_num))]
    push_cast at h; linarith
  have b3 : 31 / 20 < Real.logb 2 3 := by
    have h := Real.log_lt_log (by positivity) (show (2 : ℝ) ^ 31 < 3 ^ 20 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    rw [Real.logb, lt_div_iff₀ (Real.log_pos (by norm_num))]
    push_cast at h; linarith
  have hb : IsBinaryChannel vanDamChannel :=
    ⟨fun x0 x1 a m' => by unfold vanDamChannel; split_ifs <;> norm_num,
      fun x0 x1 a => by simp [vanDamChannel]⟩
  refine ⟨fun P x0 x1 y m b => ?_, hL, hR, by linarith, fun h => ?_⟩
  · fin_cases x0 <;> fin_cases m <;> simp [vanDamChannel, Fin.sum_univ_two]
  · have := h 0 (by norm_num) (by norm_num) vanDamChannel hb
    rw [hL, hR] at this
    linarith
