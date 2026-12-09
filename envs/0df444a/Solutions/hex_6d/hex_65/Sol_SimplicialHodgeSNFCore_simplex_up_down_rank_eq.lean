-- Prove2me | solution 1 for SimplicialHodgeSNFCore.simplex_up_down_rank_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:14:36.077908+00:00
-- url     : https://prove2.me/submissions/8678a639-13b7-4382-9212-84e4566ea2a5

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem solution (n d : Nat) (hn : 2 <= n) (hd : 1 <= d) :
    binom (n - 2) (d - 1) + binom (n - 2) d = binom (n - 1) d := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rfl
