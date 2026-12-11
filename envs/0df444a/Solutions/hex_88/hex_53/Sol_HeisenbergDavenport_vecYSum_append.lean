-- Prove2me | solution 1 for HeisenbergDavenport.vecYSum_append
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:02:50.554209+00:00
-- url     : https://prove2.me/submissions/723da69b-8171-45c5-baf8-b1d4244bdf4a

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (l1 l2 : List HElem) :
    vecYSum (l1 ++ l2) = vecYSum l1 + vecYSum l2 := by
  induction l1 with
  | nil => simp [vecYSum]
  | cons g gs ih => simp only [List.cons_append, vecYSum, ih]; omega
