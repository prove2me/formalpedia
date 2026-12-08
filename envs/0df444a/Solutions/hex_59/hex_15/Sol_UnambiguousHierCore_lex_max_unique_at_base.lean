-- Prove2me | solution 1 for UnambiguousHierCore.lex_max_unique_at_base
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:05:00.527323+00:00
-- url     : https://prove2.me/submissions/2062d82e-cdb2-4b4b-a61a-bb9747406ce0

import Definitions.hex_4a.hex_c4.Def_UnambiguousHierCore_9YZVAR

open UnambiguousHierCore

theorem solution (lo v : Nat) (hlo : lo ≤ v) (hhi : v < lo + 2 ^ 0) :
    v = lo := by
  have : 2 ^ 0 = 1 := rfl
  omega
