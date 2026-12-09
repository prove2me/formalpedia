-- Prove2me | solution 1 for CirculantCompanionCore.lucas_6k2_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:41:17.610879+00:00
-- url     : https://prove2.me/submissions/e438291e-9c27-4275-8a12-a6fecab57167

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6
import Theorems.hex_69.hex_b5.Thm_CirculantCompanionCore_lucas_mod4_step

open CirculantCompanionCore

theorem solution (k : Nat) :
    lucas (6 * k + 2) % 2 = 1 := by
  have hmod : ∀ m : Nat, lucas (6 * m + 2) % 4 = 3 := by
    intro m
    induction m with
    | zero => decide
    | succ t iht =>
      have h1 : 6 * (t + 1) + 2 = (6 * t + 2) + 6 := by omega
      rw [h1, lucas_mod4_step, iht]
  have h := hmod k
  omega
