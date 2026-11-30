-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.pairFiveS_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:03:03.156154+00:00
-- url     : https://prove2.me/submissions/c3b2d86c-c06c-4cbe-ad51-00dba2d33815

import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
import Definitions.hex_fa.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_EtalePurityContinuityOffClosedOfLocalAndChase
import Theorems.hex_d0.hex_cc.Thm_LateralTheory_CohomologicalPurity_Hs_fgt_pull
import Theorems.hex_74.hex_78.Thm_LateralTheory_CohomologicalPurity_Hs_pullComp
import Theorems.hex_47.hex_cd.Thm_LateralTheory_CohomologicalPurity_dbl_map_comp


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
    (hm : ∀ j, Mono (F.obj (op j)).hom) (hP : Mono P.hom) (i : ℤ) (hL : ∀ m, ContL q F P c m i)
    (hR : ∀ m, ContR q F P c m i) (m : ℤ) (j : J) (y : Hs q (F.obj (op j)) (m + 1) i)
    (hy : Hs.pull q (c j) (m + 1) i y = 0) :
    ∃ (k : J) (f : j ⟶ k), Hs.pull q (F.map f.op) (m + 1) i y = 0 := by
  obtain ⟨δ, hex, hnat, -⟩ := bd
  have h0 : pull _ (c j).right (tw q i) (m + 1) (Hs.fgt q _ (m + 1) i y) = 0 := by
    rw [← Hs.fgt_pull, hy, map_zero]
  obtain ⟨k, f, hk⟩ := (hR (m + 1)).2 j _ h0
  rw [← Hs.fgt_pull] at hk
  obtain ⟨a, ha⟩ := ((hex q _ (hm k) m i).2.2 _).mp hk
  have hz : δ q P m i (pull _ (c k).left (tw q i) m a) = 0 := by
    rw [← hnat q _ _ (c k) hP (hm k), ha, ← Hs.pullComp, hc, hy]
  obtain ⟨b, hb⟩ := ((hex q P hP m i).2.1 _).mp hz
  obtain ⟨l, e, he⟩ := (hR m).1 b
  obtain ⟨M, g1, g2, -⟩ := IsFilteredOrEmpty.cocone_objs k l
  have hd : pull _ (c M).left (tw q i) m (pull _ (F.map g1.op).left (tw q i) m a -
      pull _ (F.obj (op M)).hom (tw q i) m (pull _ (F.map g2.op).right (tw q i) m e)) = 0 := by
    rw [map_sub, ← GlobalTheory.EtC.pull_comp, ← Arrow.comp_left, hc, ← hb, ← he, ← GlobalTheory.EtC.pull_comp,
      ← GlobalTheory.EtC.pull_comp, ← GlobalTheory.EtC.pull_comp, Category.assoc, ← Arrow.w (F.map g2.op), ← Category.assoc, ← Arrow.comp_left, hc,
      Arrow.w (c l), sub_self]
  obtain ⟨p, h, hp⟩ := (hL m).2 M _ hd
  rw [map_sub, sub_eq_zero, ← GlobalTheory.EtC.pull_comp, ← Arrow.comp_left, ← F.map_comp, ← op_comp,
    ← GlobalTheory.EtC.pull_comp, Arrow.w (F.map h.op), GlobalTheory.EtC.pull_comp] at hp
  refine ⟨p, f ≫ g1 ≫ h, ?_⟩
  have e1 : F.map (f ≫ g1 ≫ h).op = F.map (g1 ≫ h).op ≫ F.map f.op := by rw [op_comp, F.map_comp]
  rw [e1, Hs.pullComp, ← ha, hnat q _ _ _ (hm p) (hm k), hp]
  exact ((hex q _ (hm p) m i).2.1 _).mpr ⟨_, rfl⟩
end LateralTheory.CohomologicalPurity
