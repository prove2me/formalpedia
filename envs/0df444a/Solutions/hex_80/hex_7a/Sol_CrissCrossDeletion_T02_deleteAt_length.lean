-- Prove2me | solution 1 for CrissCrossDeletion.T02_deleteAt_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:28:59.297733+00:00
-- url     : https://prove2.me/submissions/908519d7-5def-4162-bc7d-48b4a867dead

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution (k : Nat) (w : List Nat) (hk : k < w.length) :
    (deleteAt k w).length + 1 = w.length := by
  induction w generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero => simp [deleteAt]
    | succ j =>
      simp only [deleteAt, List.length_cons] at hk ⊢
      have h := ih j (by omega)
      omega
