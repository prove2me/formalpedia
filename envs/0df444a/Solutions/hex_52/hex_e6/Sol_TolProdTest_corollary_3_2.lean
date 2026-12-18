-- Prove2me | solution 1 for TolProdTest.corollary_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:38:36.28169+00:00
-- url     : https://prove2.me/submissions/26cb1f49-35e6-4130-85cf-872a853b986a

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
  set q : ℕ := max 13 ⌈3 / ε⌉₊ with hqdef
  have hq : 13 ≤ q := le_max_left _ _
  obtain ⟨h1, h2⟩ := TolProdTest.theorem_3_1 hn hd q hq ρ hρ
  have hqpos : (0 : ℝ) < q := by
    have : (0 : ℕ) < q := lt_of_lt_of_le (by norm_num) hq
    exact_mod_cast this
  have hceil : 3 / ε ≤ (q : ℝ) := by
    calc 3 / ε ≤ (⌈3 / ε⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (q : ℝ) := by exact_mod_cast le_max_right _ _
  have h3 : 3 / (q : ℝ) ≤ ε := by
    rw [div_le_iff₀ hqpos]
    rw [div_le_iff₀ hε] at hceil
    linarith
  constructor
  · linarith
  · linarith
