-- Prove2me | solution 1 for Scott1980.Neighborhood.exercise_8_20
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T23:39:21.094817+00:00
-- url     : https://prove2.me/submissions/d09618ed-de37-493a-9003-21ca4f64ed03

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} (D : NeighborhoodSystem α)

theorem solution : D ⊴ prod D D ∧ D ⊴ funSpace D D := by
  refine ⟨?_, ?_⟩
  · have hji : (proj₀ D D).comp (embedFst D D) = idMap D := by
      apply ApproximableMap.ext
      intro X₁ X₂
      constructor
      · rintro ⟨W, ⟨_, hrelD, _⟩, ⟨_, hX₂, hsub⟩⟩
        exact ⟨hrelD.1, hX₂, hrelD.2.2.trans hsub⟩
      · rintro ⟨hX₁, hX₂, hsub⟩
        refine ⟨prodNbhd X₁ D.master,
          ⟨prod_mem_prodNbhd hX₁ D.master_mem,
            ⟨hX₁, by rw [inl_preimage_prodNbhd]; exact hX₁,
              by rw [inl_preimage_prodNbhd]⟩,
            ⟨hX₁, by rw [inr_preimage_prodNbhd]; exact D.bot.master_mem⟩⟩,
          ⟨prod_mem_prodNbhd hX₁ D.master_mem, hX₂,
            by rw [inl_preimage_prodNbhd]; exact hsub⟩⟩
    have hij : (embedFst D D).comp (proj₀ D D) ≤ idMap (prod D D) := by
      intro W₁ W₂
      rintro ⟨X, ⟨hW₁, hX, hsubX⟩, ⟨hW₂, ⟨_, _, hXsub⟩, hbot⟩⟩
      rw [constMap_rel] at hbot
      have hbot' : Sum.inr ⁻¹' W₂ = D.master := by
        have hm := hbot.2
        rw [mem_bot] at hm
        exact hm
      refine ⟨hW₁, hW₂, ?_⟩
      rw [prodNbhd_preimage hW₁, prodNbhd_preimage hW₂, prodNbhd_subset_iff]
      refine ⟨hsubX.trans hXsub, ?_⟩
      rw [hbot']
      exact D.sub_master (prod_mem_inr hW₁)
    exact ⟨Dprime (embedFst D D) (proj₀ D D), Dprime_subsystem (embedFst D D) (proj₀ D D),
      ⟨dprimeEquiv (embedFst D D) (proj₀ D D) hji hij⟩⟩
  · have hji : (evalBotMap D D).comp (constFunMap D D) = idMap D := by
      apply ApproximableMap.ext
      intro X Z
      constructor
      · rintro ⟨W, ⟨hX, hW, hgmem⟩, ⟨P, ⟨hP, hWinl, hbot⟩, ⟨_, _, _, hZ, hforall⟩⟩⟩
        have hm := hbot.2
        rw [mem_bot] at hm
        have hfP : gSection (proj₀ D D) hX ∈ Sum.inl ⁻¹' P := hWinl.2.2 hgmem
        have hfrel := hforall (gSection (proj₀ D D) hX) hfP
        rw [hm] at hfrel
        change (proj₀ D D).rel (prodNbhd X D.master) Z at hfrel
        rw [proj₀_rel, inl_preimage_prodNbhd] at hfrel
        exact ⟨hX, hZ, hfrel.2.2⟩
      · rintro ⟨hX, hZ, hXZ⟩
        refine ⟨step D.master Z, ⟨hX, step_mem D.master_mem hZ, ?_⟩,
          ⟨prodNbhd (step D.master Z) D.master, ?_, ?_⟩⟩
        · show (proj₀ D D).rel (prodNbhd X D.master) Z
          exact ⟨prod_mem_prodNbhd hX D.master_mem, hZ, by rw [inl_preimage_prodNbhd]; exact hXZ⟩
        · refine ⟨prod_mem_prodNbhd (step_mem D.master_mem hZ) D.master_mem, ?_, ?_⟩
          · exact ⟨step_mem D.master_mem hZ,
              by rw [inl_preimage_prodNbhd]; exact step_mem D.master_mem hZ,
              by rw [inl_preimage_prodNbhd]⟩
          · refine ⟨step_mem D.master_mem hZ, ?_⟩
            rw [inr_preimage_prodNbhd]
            exact D.bot.master_mem
        · refine ⟨prod_mem_prodNbhd (step_mem D.master_mem hZ) D.master_mem, ?_⟩
          rw [inl_preimage_prodNbhd, inr_preimage_prodNbhd]
          exact ⟨step_mem D.master_mem hZ, D.master_mem, hZ, fun _ hf => hf⟩
    have hij : (constFunMap D D).comp (evalBotMap D D) ≤ idMap (funSpace D D) := by
      intro W₁ W₂
      rintro ⟨Z, ⟨P, ⟨hP, ⟨hW₁, _, hW₁_sub⟩, ⟨_, hbot⟩⟩, ⟨_, _, _, hZeval, hforall⟩⟩,
        ⟨hZ, hW₂, hgmem⟩⟩
      rw [mem_bot] at hbot
      refine ⟨hW₁, hW₂, fun f hfW₁ => ?_⟩
      refine funSpace_mem_up_closed hW₂ hgmem ?_
      intro Y S hrel
      change (proj₀ D D).rel (prodNbhd Z Y) S at hrel
      rw [proj₀_rel, inl_preimage_prodNbhd] at hrel
      have hY : D.mem Y := (prod_mem_prodNbhd_iff.mp hrel.1).2
      have hS : D.mem S := hrel.2.1
      have hZS : Z ⊆ S := hrel.2.2
      have hfrel : f.rel D.master Z := by
        have := hforall f (hW₁_sub hfW₁)
        rwa [hbot] at this
      exact f.mono hfrel (D.sub_master hY) hZS hY hS
    exact ⟨Dprime (constFunMap D D) (evalBotMap D D),
      Dprime_subsystem (constFunMap D D) (evalBotMap D D),
      ⟨dprimeEquiv (constFunMap D D) (evalBotMap D D) hji hij⟩⟩
