-- Prove2me | solution 1 for PolyReconfigCore.basic_2d_switch_xray_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:29:52.003424+00:00
-- url     : https://prove2.me/submissions/14c9a42b-6732-411b-8f29-50c612be2518

import Definitions.hex_cc.hex_32.Def_PolyReconfigCore_8W0SRK

open PolyReconfigCore

theorem solution (a b c d s : Int) :
    ((a + s) + (b - s) = a + b) ∧
    ((c - s) + (d + s) = c + d) ∧
    ((a + s) + (c - s) = a + c) ∧
    ((b - s) + (d + s) = b + d) := by
  refine ⟨by omega, by omega, by omega, by omega⟩
