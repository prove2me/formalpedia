-- Prove2me | solution 1 for PathJoinMonoid.T04_psi_preserves_det_entry
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:29:11.154272+00:00
-- url     : https://prove2.me/submissions/31cdb993-0431-4b1e-983e-678e4b453d7b

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution (x : Mat2) : (psi x).a = x.a := by
  rcases x with ⟨a, b, c, d⟩
  simp only [psi, E1, mul]
  omega
