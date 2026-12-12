-- Prove2me | solution 1 for PermutationRootsConjTExt.even_cycle_next_term_exceeds_2m_plus_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:14:17.532268+00:00
-- url     : https://prove2.me/submissions/2bbfe6dc-b0e2-4f22-8135-87e568c720d3

import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1

open PermutationRootsConjTExt

theorem solution (m : Nat) (hm : m ≥ 2) :
    4 * m > 2 * m + 2 ∧ 6 * m > 2 * m + 2 := by
  exact ⟨by omega, by omega⟩
