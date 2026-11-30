-- Prove2me | solution 2 for Scott1980.Neighborhood.principal_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:34.098141+00:00
-- url     : https://prove2.me/submissions/905c4264-00a2-4901-b391-c5a8ec4d5870

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Theorems.hex_ed.hex_74.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iSupDirected


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {γ : Type u} {V : NeighborhoodSystem γ}
namespace Scott1980.Neighborhood
theorem _root_.solution {X : Set γ} (hX : V.mem X) {I : Type*} [Nonempty I]
    (d : I → V.Element) (hdir : ∀ i j, ∃ k, d i ≤ d k ∧ d j ≤ d k)
    (h : V.principal hX ≤ iSupDirected d hdir) : ∃ i, V.principal hX ≤ d i := by
  obtain ⟨i, hi⟩ := (mem_iSupDirected d hdir).mp (h X ⟨hX, subset_rfl⟩)
  exact ⟨i, fun _ ⟨hW, hXW⟩ => (d i).up_mem hi hW hXW⟩
end Scott1980.Neighborhood
