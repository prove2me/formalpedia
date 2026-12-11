-- Prove2me | solution 2 for HeisenbergDavenport.vecXSum_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:06:06.660581+00:00
-- url     : https://prove2.me/submissions/db6a994e-f028-4c7b-af3f-b9e7e1dad1eb

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (l1 l2 : List HElem) :
    vecXSum (l1 ++ l2) = vecXSum l1 + vecXSum l2 := by
  induction l1 with
  | nil => simp [vecXSum]
  | cons g gs ih => simp [vecXSum, ih, Int.add_assoc]
