-- Prove2me | solution 1 for GJoinMultipartiteSNFCore.thm3_unit_count_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:59:42.784007+00:00
-- url     : https://prove2.me/submissions/1bed203a-0dc2-4213-ac50-b8ae8624a98d

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem solution (n : Nat) :
    (if n % 2 = 1 then n - 1 else n) = 2 * (n / 2) := by
  split <;> omega
