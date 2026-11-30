-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.pairFiveR_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:44.279986+00:00
-- url     : https://prove2.me/submissions/f8e01b0e-e588-4692-8394-906ad4663a07

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
import Theorems.hex_d0.hex_cc.Thm_LateralTheory_CohomologicalPurity_Hs_fgt_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (bd : LeafBd) (q : ℕ) {J : Type} [SmallCategory J] [IsFiltered J] (F : Jᵒᵖ ⥤ Arrow Spc)
    (P : Arrow Spc) (c : ∀ j, P ⟶ F.obj (op j)) (hc : ∀ j k (f : j ⟶ k), c k ≫ F.map f.op = c j)
    (hm : ∀ j, Mono (F.obj (op j)).hom) (hP : Mono P.hom) (i n : ℤ) (hL : ContL q F P c n i)
    (hS : ∀ m, ContS q F P c m i) (x : Ht q P.right n i) :
    ∃ j, ∃ y, pull _ (c j).right (tw q i) n y = x := by
  obtain ⟨δ, hex, hnat, -⟩ := bd
  obtain ⟨j, y, hy⟩ := hL.1 (pull _ P.hom (tw q i) n x)
  have hδ : δ q P n i (pull _ P.hom (tw q i) n x) = 0 := ((hex q P hP n i).2.1 _).mpr ⟨x, rfl⟩
  have h1 : Hs.pull q (c j) _ _ (δ q (F.obj (op j)) n i y) = 0 := by
    rw [hnat q _ _ (c j) hP (hm j) n i y, hy, hδ]
  obtain ⟨k, f, hk⟩ := (hS (n + 1)).2 j _ h1
  rw [hnat q _ _ (F.map f.op) (hm k) (hm j)] at hk
  obtain ⟨z, hz⟩ := ((hex q _ (hm k) n i).2.1 _).mp hk
  have hres : pull _ P.hom (tw q i) n (x - pull _ (c k).right (tw q i) n z) = 0 := by
    rw [map_sub, ← GlobalTheory.EtC.pull_comp, ← Arrow.w (c k), GlobalTheory.EtC.pull_comp, hz, ← GlobalTheory.EtC.pull_comp, ← Arrow.comp_left, hc, hy, sub_self]
  obtain ⟨s, hs⟩ := ((hex q P hP n i).1 _).mp hres
  obtain ⟨l, w, hw⟩ := (hS n).1 s
  refine ⟨IsFiltered.max k l, pull _ (F.map (IsFiltered.leftToMax k l).op).right (tw q i) n z +
    pull _ (F.map (IsFiltered.rightToMax k l).op).right (tw q i) n (Hs.fgt q _ n i w), ?_⟩
  rw [map_add, ← GlobalTheory.EtC.pull_comp, ← GlobalTheory.EtC.pull_comp, ← Arrow.comp_right, ← Arrow.comp_right, hc, hc, ← Hs.fgt_pull, hw, hs,
    add_sub_cancel]
end LateralTheory.CohomologicalPurity
