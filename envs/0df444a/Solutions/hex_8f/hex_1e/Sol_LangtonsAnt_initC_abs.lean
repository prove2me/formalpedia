-- Prove2me | solution 1 for LangtonsAnt.initC_abs
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:57.315628+00:00
-- url     : https://prove2.me/submissions/e6fe943c-21bd-4900-ab85-e25966bca908

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker

open LangtonsAnt in
theorem solution (cells : List Cell) : (initC cells).abs = ofCells cells := by
  apply State.ext
  · funext z
    show (Std.HashSet.ofList cells).contains z = decide (z ∈ cells)
    rw [Std.HashSet.contains_ofList]
    simp
  · rfl
  · rfl
