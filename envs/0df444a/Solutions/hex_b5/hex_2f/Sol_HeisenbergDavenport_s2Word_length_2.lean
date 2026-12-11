-- Prove2me | solution 2 for HeisenbergDavenport.s2Word_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:09:22.01505+00:00
-- url     : https://prove2.me/submissions/b31b448d-0931-4990-a2ed-4b43c1bb716d

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (k : Nat) (hk : 1 ≤ k) :
    (s2Word k).length = 3 * (2 * k + 1) - 1 := by
  unfold s2Word
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega
