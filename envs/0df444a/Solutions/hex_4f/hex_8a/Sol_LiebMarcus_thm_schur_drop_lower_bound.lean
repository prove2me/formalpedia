-- Prove2me | solution 1 for LiebMarcus.thm_schur_drop_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:40:08.815691+00:00
-- url     : https://prove2.me/submissions/442356da-a6d3-4821-b34e-a43f7732dafa

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX
import Theorems.hex_ae.hex_4a.Thm_LiebMarcus_sumRange_succ

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (q : Nat) (a : Nat → Nat) :
    sumRange (fun k => fact (k + 1) * a (k + 1)) q ≤
    sumRange (fun k => (k + 1) * fact (k + 1) * a (k + 1)) q := by
  induction q with
  | zero =>
    simp [sumRange]
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ]
    have hterm : fact (m + 1) * a (m + 1) ≤ (m + 1) * fact (m + 1) * a (m + 1) := by
      have h1 : 1 * fact (m + 1) ≤ (m + 1) * fact (m + 1) :=
        Nat.mul_le_mul_right (fact (m + 1)) (Nat.succ_le_succ (Nat.zero_le m))
      rw [Nat.one_mul] at h1
      exact Nat.mul_le_mul_right (a (m + 1)) h1
    exact Nat.add_le_add ih hterm
