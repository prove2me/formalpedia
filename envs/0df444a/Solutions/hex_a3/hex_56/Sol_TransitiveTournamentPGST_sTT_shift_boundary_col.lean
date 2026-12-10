-- Prove2me | solution 1 for TransitiveTournamentPGST.sTT_shift_boundary_col
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:19:58.442093+00:00
-- url     : https://prove2.me/submissions/2e150581-3f63-43ef-b793-0a5c121ef15f

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (n i : Nat) (hi : i + 1 < n) :
    sTT (i + 1) 0 = - sTT i (n - 1) := by
  unfold sTT
  have h0 : 0 < i + 1 := Nat.succ_pos i
  have hnot0 : ¬ (i + 1 < 0) := Nat.not_lt_zero _
  have hlt : i < n - 1 := by omega
  simp [h0, hnot0, hlt]
