-- Prove2me | solution 1 for Scott1980.Neighborhood.embedFst_ne_embedSnd_of_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T23:39:18.700913+00:00
-- url     : https://prove2.me/submissions/b9111bcc-2b14-4f1f-a33f-32b1df8f52dd

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v

theorem solution {α : Type u} {D : NeighborhoodSystem α} {x : D.Element}
    (hx : x ≠ D.bot) : embedFst D D ≠ embedSnd D D := by
  intro heq
  have hnot : ∃ X, x.mem X ∧ ¬ D.bot.mem X := by
    by_contra hall
    push Not at hall
    have hbot_le_x : D.bot ≤ x := by
      intro Y hY
      rw [mem_bot] at hY
      subst hY
      exact x.master_mem
    exact hx (le_antisymm (fun X hX => hall X hX) hbot_le_x)
  obtain ⟨X, hxX, hnbot⟩ := hnot
  have h1 : (embedFst D D).rel X (prodNbhd X D.master) := by
    refine ⟨prod_mem_prodNbhd (x.sub hxX) D.master_mem, ?_, ?_⟩
    · exact ⟨x.sub hxX, by rw [inl_preimage_prodNbhd]; exact x.sub hxX,
        by rw [inl_preimage_prodNbhd]⟩
    · refine ⟨x.sub hxX, ?_⟩
      rw [inr_preimage_prodNbhd]
      exact D.bot.master_mem
  rw [heq] at h1
  rcases h1 with ⟨_, hbot, _⟩
  rw [constMap_rel, inl_preimage_prodNbhd] at hbot
  exact hnbot hbot.2
