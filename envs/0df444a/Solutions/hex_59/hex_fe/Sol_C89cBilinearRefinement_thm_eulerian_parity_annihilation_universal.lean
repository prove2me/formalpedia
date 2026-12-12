-- Prove2me | solution 1 for C89cBilinearRefinement.thm_eulerian_parity_annihilation_universal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:26:45.444941+00:00
-- url     : https://prove2.me/submissions/65330716-af61-4519-a3e9-d737d9d92c9e

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution : ∀ d : List Bool, eulerianSum d = if allEven d then (2 : Int) ^ d.length else 0 := by
  intro d
  induction d with
  | nil => simp [eulerianSum, allEven]
  | cons x rest ih =>
    cases x
    · simp only [eulerianSum, allEven, ih, List.length_cons, Int.pow_succ]
      by_cases h : allEven rest = true <;> simp [h] <;> omega
    · simp only [eulerianSum, allEven, ih, List.length_cons, Int.pow_succ]
      by_cases h : allEven rest = true <;> simp [h]
