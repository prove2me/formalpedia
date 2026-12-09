-- Prove2me | solution 1 for DynApproxIdx.Main.replay_queue_catches_up
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T12:28:35.223705+00:00
-- url     : https://prove2.me/submissions/0fe25db2-5d3b-40c3-81fa-3ec42958cbf5

import Definitions.hex_ad.hex_26.Def_DynApproxIdx_Main_ReplayWork

open DynApproxIdx.Main

theorem solution (s initial : ℕ) (hs : 2 ≤ s) (hload : initial ≤ 2*s) (edits : ℕ → Bool) :
    replayBacklog (phaseLength s) 34 initial edits (phaseLength s) = 0 := by
  let q := phaseLength s
  let wait := (q+1)/2 - 1
  have hq : 1 ≤ q ∧ s ≤ 8*q := by dsimp [q, phaseLength]; omega
  have early (r : ℕ) : replayBacklog q 34 initial edits r ≤ initial + r := by
    induction r with
    | zero => simp [replayBacklog]
    | succ r ih =>
      rw [replayBacklog]
      split <;> omega
  have late (r : ℕ) :
      replayBacklog q 34 initial edits (wait+r) ≤ (initial + wait) - 33*r := by
    induction r with
    | zero => simpa using early wait
    | succ r ih =>
      rw [← Nat.add_assoc, replayBacklog]
      have hserve : (q+1)/2 ≤ wait+r+1 := by dsimp [wait]; omega
      rw [if_pos hserve]
      split <;> omega
  have hw : wait ≤ q := by dsimp [wait]; omega
  have h := late (q-wait)
  rw [Nat.add_sub_of_le hw] at h
  change replayBacklog q 34 initial edits q = 0
  dsimp [wait] at h
  omega
