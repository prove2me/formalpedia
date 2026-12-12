-- Prove2me | solution 2 for C89cBilinearRefinement.thm_eulerian_parity_annihilation_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:31:10.814405+00:00
-- url     : https://prove2.me/submissions/fdd48a14-3b65-4aab-8ba0-1c046ccc4c95

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    ∀ d : List Bool, eulerianSum d = if allEven d then (2 : Int) ^ d.length else 0
  | [] => rfl
  | false :: rest => by
    have ih := solution rest
    simp only [eulerianSum, allEven, Bool.not_false, Bool.true_and, List.length_cons, ih]
    cases allEven rest <;> simp [Int.pow_succ] <;> omega
  | true :: rest => by
    simp [eulerianSum, allEven]
