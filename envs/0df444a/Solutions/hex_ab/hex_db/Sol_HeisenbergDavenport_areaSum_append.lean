-- Prove2me | solution 1 for HeisenbergDavenport.areaSum_append
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:04:45.42351+00:00
-- url     : https://prove2.me/submissions/8dc23fe5-a8a7-4218-a23d-b52e6ba3c47f

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (l1 l2 : List HElem) :
    areaSum (l1 ++ l2) =
      areaSum l1 + areaSum l2 + (vecXSum l1 * vecYSum l2 - vecYSum l1 * vecXSum l2) := by
  have hx : ∀ l1 l2 : List HElem, vecXSum (l1 ++ l2) = vecXSum l1 + vecXSum l2 := by
    intro l1 l2; induction l1 with
    | nil => simp [vecXSum]
    | cons g gs ih => simp only [List.cons_append, vecXSum, ih]; omega
  have hy : ∀ l1 l2 : List HElem, vecYSum (l1 ++ l2) = vecYSum l1 + vecYSum l2 := by
    intro l1 l2; induction l1 with
    | nil => simp [vecYSum]
    | cons g gs ih => simp only [List.cons_append, vecYSum, ih]; omega
  induction l1 with
  | nil => simp [areaSum, vecXSum, vecYSum]
  | cons g gs ih =>
    simp only [List.cons_append, areaSum, ih, hx, hy, vecXSum, vecYSum]
    grind
