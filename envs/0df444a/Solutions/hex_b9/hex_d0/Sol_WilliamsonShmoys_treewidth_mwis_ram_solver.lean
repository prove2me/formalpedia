-- Prove2me | solution 1 for WilliamsonShmoys.treewidth_mwis_ram_solver
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:32:34.322558+00:00
-- url     : https://prove2.me/submissions/069fb446-6404-4a73-b9bc-05f2b86fb682

import Definitions.hex_b1.hex_dc.Def_WSTreewidthMWIS_5_Assembly
import Definitions.hex_d1.hex_78.Def_WilliamsonShmoys_PlanarIndependentSetRAM
import Definitions.hex_52.hex_94.Def_RobertsonSeymour1986_GM5_TreewidthLE

set_option autoImplicit false
open scoped BigOperators
open WilliamsonShmoys

theorem solution :
    ∃ (program : List PlanarRAMInstruction) (C d : ℕ),
      0 < C ∧ 0 < d ∧
      ∀ (w n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ),
        let G := SimpleGraph.fromRel (fun u v => edge u v = true)
        RobertsonSeymour1986.GM5.TreewidthLE G w →
        ∃ t : ℕ, t + 1 ≤ C * 2 ^ (d * w) * (n + 1) ^ 2 ∧
          let result := planarRAMRun program (planarRAMInput n w edge weight) t
          program[result.pc]? = some PlanarRAMInstruction.halt ∧
          (∀ i : Fin n, result.natMem (2 + n * n + i.val) ≤ 1) ∧
          G.IsIndepSet (planarRAMOutput n result : Set (Fin n)) ∧
          ∀ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) →
            ∑ i ∈ S, weight i ≤ ∑ i ∈ planarRAMOutput n result, weight i :=
  WSL.Solver.final
