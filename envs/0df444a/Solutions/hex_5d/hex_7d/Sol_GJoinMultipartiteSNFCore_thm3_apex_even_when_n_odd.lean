-- Prove2me | solution 1 for GJoinMultipartiteSNFCore.thm3_apex_even_when_n_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:59:09.655311+00:00
-- url     : https://prove2.me/submissions/2569c651-9997-4e89-b04e-83d0e4a9bd6d

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem solution (k r : Nat) :
    ((2 * k + 1 : Int) - 1 - 2 * (r : Int)) = 2 * ((k : Int) - (r : Int)) := by
  omega
