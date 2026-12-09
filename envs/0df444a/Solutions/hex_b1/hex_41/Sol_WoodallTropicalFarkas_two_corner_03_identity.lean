-- Prove2me | solution 1 for WoodallTropicalFarkas.two_corner_03_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:52:17.959328+00:00
-- url     : https://prove2.me/submissions/4a7eadff-c856-4e95-9a62-4cdf68bc0993

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution
    (m03 m30 m31 m32 n3 c30 c31 c32 b1 b2 b3 : Int)
    (hs3 : m30 + m31 + m32 + (3 * b3 - m03) = 3 * n3 + 4 * (c30 + c31 + c32)) :
    (m30 + m31 + m32) + (b1 + b2 + 2 * b3) - (2 * n3 + 3 * c30 + 3 * c31 + 2 * c32) =
    ((n3 + c30 + c31 + 2 * c32) - b3 + m03) + b1 + b2 := by
  omega
