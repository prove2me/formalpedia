-- Prove2me | solution 2 for HeisenbergDavenport.areaSum_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:06:51.370593+00:00
-- url     : https://prove2.me/submissions/e8540e8a-ecff-47b7-8e52-43a3aaff4e87

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9
import Theorems.hex_9f.hex_47.Thm_HeisenbergDavenport_vecXSum_append
import Theorems.hex_88.hex_53.Thm_HeisenbergDavenport_vecYSum_append

open HeisenbergDavenport

theorem solution (l1 l2 : List HElem) :
    areaSum (l1 ++ l2) =
      areaSum l1 + areaSum l2 + (vecXSum l1 * vecYSum l2 - vecYSum l1 * vecXSum l2) := by
  induction l1 with
  | nil => simp [areaSum, vecXSum, vecYSum]
  | cons g gs ih =>
    simp only [List.cons_append, areaSum, vecXSum, vecYSum, vecXSum_append, vecYSum_append, ih]
    simp only [Int.add_mul, Int.mul_add]
    omega
