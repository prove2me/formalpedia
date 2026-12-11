-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.figure_values
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:53:09.284756+00:00
-- url     : https://prove2.me/submissions/76e046d0-f998-42b9-8313-235ae3057004

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib
open BassanSimonSkermanSpiro2026

set_option maxRecDepth 100000 in
theorem solution :
    conductance (SimpleGraph.fromRel (fun i j : Fin 5 => i.val + j.val ≠ 1)) = 5 / 7 ∧
      conductance (SimpleGraph.fromRel (fun i j : Fin 7 => i.val + j.val ≠ 1)) = 11 / 17 ∧
      conductance (SimpleGraph.fromRel (fun i j : Fin 5 => i.val / 2 ≠ j.val / 2)) = 2 / 3 ∧
      conductance (SimpleGraph.fromRel (fun i j : Fin 5 => min i.val 2 ≠ min j.val 2)) = 2 / 3 ∧
      conductance (SimpleGraph.fromRel (fun i j : Fin 6 => min i.val 3 ≠ min j.val 3)) = 7 / 11 ∧
      conductance (SimpleGraph.fromRel (fun i j : Fin 7 => 3 ≤ i.val ∨ 3 ≤ j.val)) = 5 / 8 ∧
      conductance (SimpleGraph.fromRel (fun i j : Fin 8 => min i.val 3 ≠ min j.val 3)) = 5 / 8 := by
  unfold conductance properSets condSet edgesBetween vol; decide +kernel
