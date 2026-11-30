-- Prove2me | solution 1 for Scott1980.Neighborhood.trianglelefteq_prod_snd
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T23:39:16.630918+00:00
-- url     : https://prove2.me/submissions/2d990166-6beb-4b6a-8c96-5bada8731cb6

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)

theorem solution : B ⊴ prod A B := by
  have hji : (proj₁ A B).comp (embedSnd A B) = idMap B := by
    apply ApproximableMap.ext
    intro Y₁ Y₂
    constructor
    · rintro ⟨W, ⟨_, _, hrelB⟩, ⟨_, hY₂, hsub⟩⟩
      exact ⟨hrelB.1, hY₂, hrelB.2.2.trans hsub⟩
    · rintro ⟨hY₁, hY₂, hsub⟩
      refine ⟨prodNbhd A.master Y₁,
        ⟨prod_mem_prodNbhd A.master_mem hY₁,
          ⟨hY₁, by rw [inl_preimage_prodNbhd]; exact A.bot.master_mem⟩,
          ⟨hY₁, by rw [inr_preimage_prodNbhd]; exact hY₁,
            by rw [inr_preimage_prodNbhd]⟩⟩,
        ⟨prod_mem_prodNbhd A.master_mem hY₁, hY₂,
          by rw [inr_preimage_prodNbhd]; exact hsub⟩⟩
  have hij : (embedSnd A B).comp (proj₁ A B) ≤ idMap (prod A B) := by
    intro W₁ W₂
    rintro ⟨Y, ⟨hW₁, hY, hsubY⟩, ⟨hW₂, hbot, _, _, hYsub⟩⟩
    rw [constMap_rel] at hbot
    have hbot' : Sum.inl ⁻¹' W₂ = A.master := by
      have hm := hbot.2
      rw [mem_bot] at hm
      exact hm
    refine ⟨hW₁, hW₂, ?_⟩
    rw [prodNbhd_preimage hW₁, prodNbhd_preimage hW₂, prodNbhd_subset_iff]
    refine ⟨?_, hsubY.trans hYsub⟩
    rw [hbot']
    exact A.sub_master (prod_mem_inl hW₁)
  exact ⟨Dprime (embedSnd A B) (proj₁ A B), Dprime_subsystem (embedSnd A B) (proj₁ A B),
    ⟨dprimeEquiv (embedSnd A B) (proj₁ A B) hji hij⟩⟩
