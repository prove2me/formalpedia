-- Prove2me | solution 1 for PathJoinMonoid.T09_M13_det_zero_or_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:30:29.924622+00:00
-- url     : https://prove2.me/submissions/ffff7cfd-f684-4f7d-82de-30ced2a64dca

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution :
    M13.all (fun x => intEq (det x) 0 || intEq (det x) 1) = true := by
  rfl
