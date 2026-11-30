-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.exists_total_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:24:18.939373+00:00
-- url     : https://prove2.me/submissions/562e60c0-952d-4798-98ff-dd8299cb53f5

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic
import Definitions.hex_8d.hex_80.Def_Scott1980_Neighborhood_Exercise124
import Theorems.hex_f3.hex_37.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_chainUnion

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (x : V.Element) : ∃ t, V.IsTotal t ∧ x ≤ t := by
  obtain ⟨m, hxm, hmax⟩ :=
    zorn_le_nonempty_Ici₀ x
      (fun c _ hchain y hy =>
        ⟨V.chainUnion c ⟨y, hy⟩ hchain, fun z hz => V.le_chainUnion c ⟨y, hy⟩ hchain hz⟩)
      x le_rfl
  exact ⟨m, fun y hy => hmax hy, hxm⟩
end Scott1980.Neighborhood.NeighborhoodSystem
