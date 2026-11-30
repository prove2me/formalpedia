-- Prove2me | solution 1 for Scott1980.Neighborhood.Theorem56Full.component_tupleMap_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:09:29.068877+00:00
-- url     : https://prove2.me/submissions/77a27e85-6e98-400c-9139-da84620e2734

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Mathlib.Computability.PartrecBasis
import Definitions.hex_e0.hex_db.Def_Scott1980_Neighborhood_Theorem56Full
import Theorems.hex_50.hex_49.Thm_Scott1980_Neighborhood_Theorem56Full_component_push_succ
import Theorems.hex_69.hex_de.Thm_Scott1980_Neighborhood_Theorem56Full_tupleMap_succ
import Theorems.hex_5f.hex_4d.Thm_Scott1980_Neighborhood_Theorem56Full_component_bot
import Theorems.hex_33.hex_ce.Thm_Scott1980_Neighborhood_Theorem56Full_tupleMap_zero
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_b8.hex_2d.Thm_Scott1980_Neighborhood_Example43_predMap_bot
import Theorems.hex_cf.hex_38.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_succ
import Theorems.hex_98.hex_0a.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_zero
import Theorems.hex_ca.hex_85.Thm_Scott1980_Neighborhood_Example43_succMap_bot
import Theorems.hex_0e.hex_7e.Thm_Scott1980_Neighborhood_Example43_succMap_natElem
import Theorems.hex_ec.hex_79.Thm_Scott1980_Neighborhood_Example43_zeroMap_bot
import Theorems.hex_60.hex_4b.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_succ
import Theorems.hex_9c.hex_6c.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_zero
import Theorems.hex_0c.hex_0b.Thm_Scott1980_Neighborhood_toElementMap_paired


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Theorem56Full
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Example43 (N natElem zeroElt succMap predMap zeroMap
  succMap_natElem succMap_bot predMap_natElem_succ predMap_natElem_zero predMap_bot
  zeroMap_natElem_zero zeroMap_natElem_succ zeroMap_bot constLiftN)
open Scott1980.Neighborhood.Exercise326 (cond)
open Scott1980.Neighborhood.Exercise511 (head tail push)
namespace Scott1980.Neighborhood.Theorem56Full
theorem _root_.solution : ∀ (n : ℕ) (gs : Fin n → ApproximableMap 𝒩 N) (z : 𝒩.Element)
    (i : ℕ), n ≤ i → component ((tupleMap n gs).toElementMap z) i = N.bot
  | 0, gs, z, i, _ => by rw [tupleMap_zero, toElementMap_constMap, component_bot]
  | n + 1, gs, z, i, hi => by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [tupleMap_succ, toElementMap_comp, toElementMap_paired, component_push_succ]
      exact solution n (fun k => gs k.succ) z j (by omega)
end Scott1980.Neighborhood.Theorem56Full
