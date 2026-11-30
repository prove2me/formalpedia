-- Prove2me | solution 1 for Montgomery.mem_cl_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:31:41.610564+00:00
-- url     : https://prove2.me/submissions/504cd751-5729-4396-91db-7fd93d61b3eb

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_d1.hex_c9.Thm_Montgomery_injOn_part_of_isClique


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) {I : Finset (Fin r)} {t : Finset V} :
    t ∈ cl G part I ↔ G.IsClique (t : Set V) ∧ t.image part = I := by
  simp only [cl, mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    rw [← h3, card_image_of_injOn (injOn_part_of_isClique hG h1)]
end Montgomery
