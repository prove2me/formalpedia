-- Prove2me | solution 1 for HeisenbergDavenport.vecXSum_append
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:02:37.341498+00:00
-- url     : https://prove2.me/submissions/f8925745-28c5-4504-86eb-7525a7de702c

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (l1 l2 : List HElem) :
    vecXSum (l1 ++ l2) = vecXSum l1 + vecXSum l2 := by
  induction l1 with
  | nil => simp [vecXSum]
  | cons g gs ih => simp only [List.cons_append, vecXSum, ih]; omega
