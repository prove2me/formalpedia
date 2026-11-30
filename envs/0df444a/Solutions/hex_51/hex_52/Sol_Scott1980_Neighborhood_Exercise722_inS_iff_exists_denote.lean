-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise722.inS_iff_exists_denote
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:15.00546+00:00
-- url     : https://prove2.me/submissions/8569b52f-8329-4fd4-94dc-f7c5c9223029

import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Theorems.hex_26.hex_8e.Thm_Scott1980_Neighborhood_Exercise722_InS_denote_of_nonempty
import Theorems.hex_72.hex_b3.Thm_Scott1980_Neighborhood_Exercise722_InS_exists_denote

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution {X : Set (List Bool)} :
    InS X ↔ ∃ e : SExpr, denote e = X ∧ X.Nonempty := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := InS_exists_denote h
    exact ⟨e, he, h.nonempty⟩
  · rintro ⟨e, rfl, hne⟩
    exact InS_denote_of_nonempty hne
end Scott1980.Neighborhood.Exercise722
