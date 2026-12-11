-- Prove2me | solution 2 for SU2Migdal.four_face_telescoping
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:17:28.516367+00:00
-- url     : https://prove2.me/submissions/d7fcc38e-923f-41ab-aac8-7b36bcc738a2

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (d1 d2 d3 d4 : Int) :
    (d1 - d4) * (d1 + d4) + (d3 - d2) * (d3 + d2) =
      d1 * d1 - d2 * d2 + d3 * d3 - d4 * d4
    ∧
    (d1 + d4) - (d3 + d2) = -(d2 - d1) + (d4 - d3) := by
  constructor <;> grind
