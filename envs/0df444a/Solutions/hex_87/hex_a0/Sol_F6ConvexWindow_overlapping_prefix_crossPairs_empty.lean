-- Prove2me | solution 1 for F6ConvexWindow.overlapping_prefix_crossPairs_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T11:01:39.424389+00:00
-- url     : https://prove2.me/submissions/090a3f09-a932-4ef2-82b4-c68b039a4bbd

import Definitions.hex_70.hex_88.Def_StableMarriageF6_F6ConvexWindowFull
import Definitions.hex_4e.hex_5a.Def_StableMarriageF6_F6ConvexWindowN15
import Theorems.hex_10.hex_8a.Thm_F6ConvexWindow_mem_tripleUnion
import Theorems.hex_f8.hex_a6.Thm_F6ConvexWindow_overlapping_triples_comparable
import Theorems.hex_c4.hex_af.Thm_F6ConvexWindow_earlier_prefix_lt_new
import Theorems.hex_cc.hex_2b.Thm_F6ConvexWindow_ChainDecomposition_mem_part
import Theorems.hex_f7.hex_cf.Thm_F6ConvexWindow_mem_Inc
import Theorems.hex_b8.hex_18.Thm_F6ConvexWindow_mem_antichains
import Theorems.hex_72.hex_12.Thm_F6ConvexWindow_mem_ideal
attribute [local simp] F6ConvexWindow.ChainDecomposition.mem_part
attribute [local simp] F6ConvexWindow.mem_Inc
attribute [local simp] F6ConvexWindow.mem_antichains
attribute [local simp] F6ConvexWindow.mem_ideal


attribute [local simp] F6ConvexWindow.mem_tripleUnion

set_option autoImplicit true
noncomputable section
open F6ConvexWindow
open Finset
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [PartialOrder V]
namespace F6ConvexWindow
theorem _root_.solution (hw : WidthLE (V := V) 3) (hci : CI2 (V := V))
    {G : Finset (Finset V)} (hg : ∀ R ∈ G, IsTriple R) {S T : Finset V}
    (hSG : S ∈ G) (hSmax : ∀ R ∈ G, (ideal R).card ≤ (ideal S).card)
    (ht : IsTriple T) (hST : ideal S ⊆ ideal T) (hover : (S ∩ T).Nonempty) :
    crossPairs (tripleUnion G \ T) (T \ tripleUnion G) = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro P hP
  obtain ⟨x, hx, hPx⟩ := mem_biUnion.mp hP
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hPx
  obtain ⟨hy, hxy⟩ := mem_filter.mp hy
  have hyS : y ∉ S := fun h => (mem_sdiff.mp hy).2 (mem_tripleUnion.mpr ⟨S, hSG, h⟩)
  by_cases hxS : x ∈ S
  · exact hxy.1 (overlapping_triples_comparable hw hci (hg S hSG) ht hST hover
      hxS (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1 hyS).le
  · exact hxy.1 (earlier_prefix_lt_new hw hci hg hSG hSmax ht hST
      (mem_sdiff.mp hx).1 hxS (mem_sdiff.mp hy).1 hyS).le
end F6ConvexWindow
