-- Prove2me | solution 1 for TransitiveTournamentPGST.sTT_shift_boundary_row
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:19:47.055156+00:00
-- url     : https://prove2.me/submissions/f78f72b2-b8a6-4aaa-adac-601bdadea237

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (n j : Nat) (hj : j + 1 < n) :
    sTT 0 (j + 1) = - sTT (n - 1) j := by
  unfold sTT
  have h0 : 0 < j + 1 := Nat.succ_pos j
  have hlt : j < n - 1 := by omega
  have hnot : ¬ (n - 1 < j) := by omega
  simp [h0, hlt, hnot]
