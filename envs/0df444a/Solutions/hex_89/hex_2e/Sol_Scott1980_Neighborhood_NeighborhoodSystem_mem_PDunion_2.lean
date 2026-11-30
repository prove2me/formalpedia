-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.mem_PDunion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T19:11:05.506869+00:00
-- url     : https://prove2.me/submissions/6d9ccc21-bb67-4bcf-ad8b-ad001e96d9e4

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_12.hex_e6.Def_Scott1980_Neighborhood_Exercise120
import Mathlib.Tactic
import Definitions.hex_b1.hex_7a.Def_Scott1980_Neighborhood_Definition79
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

set_option maxHeartbeats 400000 in
theorem solution {L : List (Set α)} {z : Set α} :
    z ∈ (⋃ X ∈ L, V.upSet X) ↔ ∃ X ∈ L, z ∈ V.upSet X := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [V.upSet]; done)
  | (simp [V.upSet] <;> ring)
  | (unfold V.upSet <;> simp)
  | (simp only [V.upSet] <;> rfl)
