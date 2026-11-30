-- Prove2me | solution 1 for Scott1980.Neighborhood.Theorem56Full.iterVal_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:21:41.3381+00:00
-- url     : https://prove2.me/submissions/e43f1b98-b217-42e7-b9e9-d0c3fa9a0c83

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Mathlib.Computability.PartrecBasis
import Definitions.hex_e0.hex_db.Def_Scott1980_Neighborhood_Theorem56Full
import Theorems.hex_38.hex_6c.Thm_Scott1980_Neighborhood_Theorem56Full_lamDef_coe_val
import Theorems.hex_cd.hex_69.Thm_Scott1980_Neighborhood_Theorem56Full_push_natElem_vecElem
import Theorems.hex_1f.hex_6b.Thm_Scott1980_Neighborhood_Theorem56Full_iterVal_zero
import Theorems.hex_55.hex_dd.Thm_Scott1980_Neighborhood_Theorem56Full_iterVal_succ
import Theorems.hex_b8.hex_2d.Thm_Scott1980_Neighborhood_Example43_predMap_bot
import Theorems.hex_cf.hex_38.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_succ
import Theorems.hex_98.hex_0a.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_zero
import Theorems.hex_ca.hex_85.Thm_Scott1980_Neighborhood_Example43_succMap_bot
import Theorems.hex_0e.hex_7e.Thm_Scott1980_Neighborhood_Example43_succMap_natElem
import Theorems.hex_ec.hex_79.Thm_Scott1980_Neighborhood_Example43_zeroMap_bot
import Theorems.hex_60.hex_4b.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_succ
import Theorems.hex_9c.hex_6c.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_zero
import Theorems.hex_e4.hex_69.Thm_Scott1980_Neighborhood_Exercise326_cond_false
import Theorems.hex_86.hex_be.Thm_Scott1980_Neighborhood_Exercise511_head_push
import Theorems.hex_8b.hex_2e.Thm_Scott1980_Neighborhood_Exercise511_tail_push


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Theorem56Full
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Example43 (N natElem zeroElt succMap predMap zeroMap
  succMap_natElem succMap_bot predMap_natElem_succ predMap_natElem_zero predMap_bot
  zeroMap_natElem_zero zeroMap_natElem_succ zeroMap_bot constLiftN)
open Scott1980.Neighborhood.Exercise326 (cond)
open Scott1980.Neighborhood.Exercise511 (head tail push)
variable (φf : ApproximableMap 𝒩 N)
namespace Scott1980.Neighborhood.Theorem56Full
theorem _root_.solution {n : ℕ} {f : List.Vector ℕ (n + 1) → ℕ}
    (hf : LamDef φf (f : List.Vector ℕ (n + 1) →. ℕ)) (v : List.Vector ℕ n)
    (hdiv : ∀ k, f (k ::ᵥ v) ≠ 0) :
    ∀ m k, (toApproxMap ((findOp φf).iterElem m)).toElementMap (vecElem (k ::ᵥ v)) = N.bot := by
  intro m
  induction m with
  | zero => intro k; exact iterVal_zero φf (vecElem (k ::ᵥ v))
  | succ m ih =>
    intro k
    have hne := hdiv k
    obtain ⟨j, hj⟩ : ∃ j, f (k ::ᵥ v) = j + 1 := ⟨f (k ::ᵥ v) - 1, by omega⟩
    rw [← push_natElem_vecElem, iterVal_succ, Exercise511.head_push, Exercise511.tail_push,
      push_natElem_vecElem, lamDef_coe_val hf (k ::ᵥ v), hj, zeroMap_natElem_succ,
      Exercise326.cond_false, succMap_natElem, push_natElem_vecElem]
    exact ih (k + 1)
end Scott1980.Neighborhood.Theorem56Full
