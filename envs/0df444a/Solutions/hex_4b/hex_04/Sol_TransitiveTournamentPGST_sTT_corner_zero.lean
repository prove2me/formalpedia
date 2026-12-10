-- Prove2me | solution 1 for TransitiveTournamentPGST.sTT_corner_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:20:15.035476+00:00
-- url     : https://prove2.me/submissions/422f6bcf-23ba-484f-b529-9596540d4714

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (n : Nat) :
    sTT 0 0 = sTT (n - 1) (n - 1) := by
  unfold sTT
  simp
