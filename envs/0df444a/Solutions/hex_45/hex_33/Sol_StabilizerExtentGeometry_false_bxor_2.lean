-- Prove2me | solution 2 for StabilizerExtentGeometry.false_bxor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:05:50.249773+00:00
-- url     : https://prove2.me/submissions/28a0944d-65ca-4cfb-b8a0-63a29056b7ef

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution (a : Bool) : xor false a = a := by
  cases a <;> rfl
