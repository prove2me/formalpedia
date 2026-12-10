-- Prove2me | solution 1 for HypergraphSreChasm.max_even_rank_parity_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:48:34.41896+00:00
-- url     : https://prove2.me/submissions/faa615d7-649f-4bc4-9230-f7e8140bd5f1

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution (m : Nat) :
    2 * (((2 * m + 1) - 1) / 2) = 2 * m ∧
    2 * (((2 * m + 2) - 1) / 2) = 2 * m ∧
    2 * (((2 * m + 2) - 1) / 2) + 2 = 2 * m + 2 := by
  omega
