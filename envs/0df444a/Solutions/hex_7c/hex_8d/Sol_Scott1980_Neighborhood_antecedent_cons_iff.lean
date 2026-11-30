-- Prove2me | solution 1 for Scott1980.Neighborhood.antecedent_cons_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:24.092262+00:00
-- url     : https://prove2.me/submissions/9da572ae-00a7-4a9f-a4a0-82fe7e1d1049

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_30.hex_71.Thm_Scott1980_Neighborhood_mem_interFrom
import Theorems.hex_2d.hex_8e.Thm_Scott1980_Neighborhood_interFrom_mem_of_witness
import Theorems.hex_68.hex_fc.Thm_Scott1980_Neighborhood_idxchain_spec

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
namespace Scott1980.Neighborhood
theorem _root_.solution (sub : List ℕ) :
    (∃ Z, V₀.mem Z ∧ ∀ e ∈ sub, Z ⊆ P₀.X e.unpair.1) ↔
      V₀.mem (interFrom P₀ V₀.master (sub.map (fun e => e.unpair.1))) := by
  constructor
  · rintro ⟨Z, hZ, hZle⟩
    refine interFrom_mem_of_witness P₀ hZ (fun z hz => ?_) V₀.master_mem
    rw [mem_interFrom]
    refine ⟨V₀.sub_master hZ hz, fun j hj => ?_⟩
    rw [List.mem_map] at hj
    obtain ⟨e, he, rfl⟩ := hj
    exact hZle e he hz
  · intro hmem
    refine ⟨P₀.X (idxchain P₀ (sub.map (fun e => e.unpair.1))), P₀.mem_X _, fun e he z hz => ?_⟩
    have hj : e.unpair.1 ∈ sub.map (fun e => e.unpair.1) := List.mem_map.mpr ⟨e, he, rfl⟩
    rw [idxchain_spec P₀ hmem] at hz
    exact (mem_interFrom P₀ |>.mp hz).2 _ hj
end Scott1980.Neighborhood
