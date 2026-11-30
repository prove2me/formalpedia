-- Prove2me | solution 1 for Montgomery.card_filter_part_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:11:05.12036+00:00
-- url     : https://prove2.me/submissions/7bab7f7b-27cc-4b5c-a35f-593b43069327

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Theorems.hex_d1.hex_c9.Thm_Montgomery_injOn_part_of_isClique
public import Theorems.hex_34.hex_53.Thm_Montgomery_image_part_eq_univ

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) {K : Finset V}
    (hK : K ∈ G.cliqueFinset r) (i : Fin r) : #{x ∈ K | part x = i} = 1 := by
  have himg := image_part_eq_univ hG hK
  have hi : i ∈ K.image part := himg ▸ mem_univ i
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
  rw [card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hy, hxy⟩
    rw [SimpleGraph.mem_cliqueFinset_iff] at hK
    exact injOn_part_of_isClique hG hK.1 hy hx hxy
  · rintro rfl
    exact ⟨hx, rfl⟩
end Montgomery
