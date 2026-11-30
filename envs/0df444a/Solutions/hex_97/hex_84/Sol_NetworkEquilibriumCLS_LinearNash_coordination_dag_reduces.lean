-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.coordination_dag_reduces
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:31:37.590947+00:00
-- url     : https://prove2.me/submissions/931cf050-7d7a-408a-9868-cdcc49af0514

import Theorems.hex_ce.hex_bc.Thm_NetworkEquilibriumCLS_LinearNash_Grid_grid_valid
import Theorems.hex_51.hex_82.Thm_NetworkEquilibriumCLS_LinearNash_Grid_grid_nash_decode
import Theorems.hex_c5.hex_01.Thm_NetworkEquilibriumCLS_LinearNash_Grid_grid_encode_poly
import Theorems.hex_94.hex_77.Thm_NetworkEquilibriumCLS_LinearNash_Grid_grid_decode_poly
import Theorems.hex_8b.hex_b4.Thm_NetworkEquilibriumCLS_LinearNash_encNetwork_injective
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity

open NetworkEquilibriumCLS.LinearNash

theorem solution : SearchReduces coordinationSearch dagSearch := by
  obtain ⟨f, hf, hfe⟩ := Grid.grid_encode_poly
  obtain ⟨g, hg, hge⟩ := Grid.grid_decode_poly
  refine ⟨f, g, hf, hg, ?_⟩
  rintro s ⟨N, hN, G, hG, rfl⟩
  obtain ⟨hv, hdag, hsimp⟩ := Grid.grid_valid N hN G hG
  refine ⟨⟨Grid.gridNet G, hv, hdag, hsimp, (hfe N hN G).symm⟩, ?_⟩
  rintro t ⟨G', -, hGe, a, rfl, ha⟩
  have h' : G' = Grid.gridNet G := encNetwork_injective _ _ (hGe.trans (hfe N hN G))
  subst h'
  exact ⟨N, hN, G, hG, rfl, Grid.decodeX G a, (hge N hN G a).symm,
    Grid.grid_nash_decode N hN G hG a ha⟩
