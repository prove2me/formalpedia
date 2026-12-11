-- Prove2me | solution 1 for PathJoinMonoid.T07_M13_multiplicatively_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:29:56.178033+00:00
-- url     : https://prove2.me/submissions/72766d3f-982d-48f5-b961-db7fcda566c1

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution :
    M13.all (fun x => M13.all (fun y => M13.contains (mul x y))) = true := by
  rfl
