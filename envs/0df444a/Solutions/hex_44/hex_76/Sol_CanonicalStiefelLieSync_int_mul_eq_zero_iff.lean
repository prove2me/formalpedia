-- Prove2me | solution 1 for CanonicalStiefelLieSync.int_mul_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:24:08.128266+00:00
-- url     : https://prove2.me/submissions/db6f45f1-4b04-42db-b9df-406632b38fc4

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (a b : Int) (h : a * b = 0) : a = 0 ∨ b = 0 :=
  Int.mul_eq_zero.mp h
