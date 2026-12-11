-- Prove2me | solution 1 for HeisenbergDavenport.s2Word_length
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:02:32.832228+00:00
-- url     : https://prove2.me/submissions/44a6bae5-44c3-4f9f-b9f7-fcedf498dc5f

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (k : Nat) (hk : 1 ≤ k) :
    (s2Word k).length = 3 * (2 * k + 1) - 1 := by
  simp [s2Word]; omega
