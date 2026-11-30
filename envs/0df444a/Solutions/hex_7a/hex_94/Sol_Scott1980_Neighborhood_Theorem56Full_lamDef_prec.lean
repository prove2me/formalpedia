-- Prove2me | solution 1 for Scott1980.Neighborhood.Theorem56Full.lamDef_prec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:27:03.613441+00:00
-- url     : https://prove2.me/submissions/a877ffb1-06bb-4bfe-be39-2aaca20aa48f

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Mathlib.Computability.PartrecBasis
import Definitions.hex_e0.hex_db.Def_Scott1980_Neighborhood_Theorem56Full
import Theorems.hex_b5.hex_2f.Thm_Scott1980_Neighborhood_Theorem56Full_lamDef_of_inner
import Theorems.hex_09.hex_32.Thm_Scott1980_Neighborhood_Theorem56Full_recMap_eval
import Theorems.hex_b8.hex_2d.Thm_Scott1980_Neighborhood_Example43_predMap_bot
import Theorems.hex_cf.hex_38.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_succ
import Theorems.hex_98.hex_0a.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_zero
import Theorems.hex_ca.hex_85.Thm_Scott1980_Neighborhood_Example43_succMap_bot
import Theorems.hex_0e.hex_7e.Thm_Scott1980_Neighborhood_Example43_succMap_natElem
import Theorems.hex_ec.hex_79.Thm_Scott1980_Neighborhood_Example43_zeroMap_bot
import Theorems.hex_60.hex_4b.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_succ
import Theorems.hex_9c.hex_6c.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_zero


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Theorem56Full
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Example43 (N natElem zeroElt succMap predMap zeroMap
  succMap_natElem succMap_bot predMap_natElem_succ predMap_natElem_zero predMap_bot
  zeroMap_natElem_zero zeroMap_natElem_succ zeroMap_bot constLiftN)
open Scott1980.Neighborhood.Exercise326 (cond)
open Scott1980.Neighborhood.Exercise511 (head tail push)
variable (φf φg : ApproximableMap 𝒩 N)
namespace Scott1980.Neighborhood.Theorem56Full
theorem _root_.solution {n : ℕ} (f₀ : List.Vector ℕ n → ℕ) (g₀ : List.Vector ℕ (n + 2) → ℕ)
    (hf : LamDef φf (f₀ : List.Vector ℕ n →. ℕ))
    (hg : LamDef φg (g₀ : List.Vector ℕ (n + 2) →. ℕ)) :
    LamDef (strictGuardN (n + 1) (recMap φf φg))
      (((fun v : List.Vector ℕ (n + 1) =>
        v.head.rec (f₀ v.tail) fun y IH => g₀ (y ::ᵥ IH ::ᵥ v.tail)) :
        List.Vector ℕ (n + 1) → ℕ) : List.Vector ℕ (n + 1) →. ℕ) := by
  refine lamDef_of_inner (recMap φf φg) _ (fun v c hc => ?_)
    (fun v hv => by rw [PFun.coe_val] at hv; exact absurd trivial hv)
  rw [PFun.coe_val, Part.mem_some_iff] at hc
  subst hc
  obtain ⟨d, u, rfl⟩ := List.Vector.exists_eq_cons v
  rw [List.Vector.head_cons, List.Vector.tail_cons]
  exact recMap_eval φf φg f₀ g₀ hf hg u d
end Scott1980.Neighborhood.Theorem56Full
