-- Prove2me | solution 2 for HeisenbergDavenport.vecYSum_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:06:18.130919+00:00
-- url     : https://prove2.me/submissions/342d2482-aa78-468e-af54-46bd401462a6

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (l1 l2 : List HElem) :
    vecYSum (l1 ++ l2) = vecYSum l1 + vecYSum l2 := by
  induction l1 with
  | nil => simp [vecYSum]
  | cons g gs ih => simp [vecYSum, ih, Int.add_assoc]
