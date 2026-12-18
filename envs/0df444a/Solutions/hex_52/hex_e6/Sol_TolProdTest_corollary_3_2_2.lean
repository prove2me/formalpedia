-- Prove2me | solution 2 for TolProdTest.corollary_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:29:19.050162+00:00
-- url     : https://prove2.me/submissions/bd955c8b-082b-4fb3-b3c8-eacf38975781

import Mathlib
import Definitions.hex_d4.hex_07.Def_TolProdTest_fC
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Theorems.hex_52.hex_d8.Thm_TolProdTest_theorem_3_1

set_option autoImplicit false

open Matrix

open TolProdTest

theorem solution {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ρ : Matrix (Config n d) (Config n d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    0 ≤ fq (max 13 ⌈3 / ε⌉₊) ρ ^ 2 - fprod ρ ^ 2 ∧
      fq (max 13 ⌈3 / ε⌉₊) ρ ^ 2 - fprod ρ ^ 2 ≤ ε := by
  have hq : 13 ≤ max 13 ⌈3 / ε⌉₊ := le_max_left _ _
  have h := theorem_3_1 hn hd (max 13 ⌈3 / ε⌉₊) hq ρ hρ
  have hq0 : (0:ℝ) < (max 13 ⌈3 / ε⌉₊ : ℕ) := by
    have : (13:ℝ) ≤ (max 13 ⌈3 / ε⌉₊ : ℕ) := by exact_mod_cast hq
    linarith
  have hceil : 3 / ε ≤ ((max 13 ⌈3 / ε⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have h3 : 3 / ((max 13 ⌈3 / ε⌉₊ : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hq0]
    rw [div_le_iff₀ hε] at hceil
    linarith
  constructor <;> linarith [h.1, h.2]
