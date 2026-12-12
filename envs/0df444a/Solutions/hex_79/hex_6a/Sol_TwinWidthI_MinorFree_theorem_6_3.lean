-- Prove2me | solution 1 for TwinWidthI.MinorFree.theorem_6_3
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:56:49.318712+00:00
-- url     : https://prove2.me/submissions/7b11a799-7a60-438d-abcc-395a3c26fc33

import Mathlib
import Definitions.hex_75.hex_f5.Def_RobertsonSeymour1986_GM5_IsMinor
import Definitions.hex_31.hex_c4.Def_TwinWidthI_MinorFree_Setting
import Theorems.hex_7e.hex_55.Thm_TwinWidthI_MinorFree_twinWidth_components
import Theorems.hex_8a.hex_ab.Thm_TwinWidthI_MinorFree_lexDFS_exists
import Theorems.hex_61.hex_f9.Thm_TwinWidthI_MinorFree_lexDFS_grid_free
import Theorems.hex_13.hex_40.Thm_TwinWidthI_MinorFree_mixedFree_of_gridFree
import Theorems.hex_d8.hex_50.Thm_TwinWidthI_MinorFree_theorem_5_8

namespace TwinWidthI.MinorFree

open SimpleGraph RobertsonSeymour1986.GM5

theorem lift_minor_induced {V W : Type} {H : SimpleGraph W} {G : SimpleGraph V}
    {s : Set V} (h : IsMinor H (G.induce s)) : IsMinor H G := by
  obtain ⟨B,c,d,e⟩ := h
  refine ⟨fun i => Subtype.val '' B i,fun i => ?_,
    fun _ _ ne => Set.disjoint_image_of_injective Subtype.val_injective (d ne),?_⟩
  · refine ⟨Set.image_nonempty.mpr (c i).1,?_⟩
    let f : (G.induce s).induce (B i) →g G.induce (Subtype.val '' B i) :=
      { toFun := fun x => ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩
        map_rel' := fun {_ _} e => e }
    refine Connected.map f ?_ (c i).2
    rintro ⟨x,⟨y,hy,rfl⟩⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  · intro i j h
    obtain ⟨x,hx,y,hy,f⟩ := e i j h
    exact ⟨x.val,⟨x,hx,rfl⟩,y.val,⟨y,hy,rfl⟩,f⟩

end TwinWidthI.MinorFree

open TwinWidthI.MinorFree

/-- Theorem 6.3, using the proof's `g(t)=2(2^(4t+1)+2)^2` rather than the printed `+1`.
The bound is the explicit one on p. 3:29. -/
theorem solution (t : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hG : ¬ RobertsonSeymour1986.GM5.IsMinor (⊤ : SimpleGraph (Fin t)) G) :
    TwinWidthI.BoolWidth.TwinWidthLE G ⌊fMF t⌋₊ := by
  apply (twinWidth_components G _).mpr
  intro c
  letI : Fintype c.supp := Fintype.ofFinite c.supp
  letI : DecidableEq c.supp := Classical.decEq c.supp
  have hc : (G.induce c.supp).Connected := c.connected_toSimpleGraph
  obtain ⟨x,hx⟩ := c.nonempty_supp
  obtain ⟨σ,par,lex,_⟩ := lexDFS_exists _ hc ⟨x,hx⟩
  have no := lexDFS_grid_free t _ hc (fun h => hG (lift_minor_induced h)) σ par lex
  exact theorem_5_8 _ σ (gMF t) (by unfold gMF; exact Nat.succ_le_of_lt (by positivity)) (mixedFree_of_gridFree _ _ no)

