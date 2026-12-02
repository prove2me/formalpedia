-- Prove2me | solution 1 for SquareMaximality.Dual.rectangleDual_exists_isLink_some_some_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:46:48.833479+00:00
-- url     : https://prove2.me/submissions/f71499d6-7f42-4852-be1e-f814ddfc0e90

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Theorems.hex_6a.hex_ef.Thm_SquareMaximality_Dual_rectangleDual_horizontal_isLink_some_some_iff
import Theorems.hex_17.hex_cd.Thm_SquareMaximality_Dual_rectangleDual_vertical_isLink_some_some_iff

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    {r s : ℕ} (f g : BoundedFace r s) :
    (∃ e : RectangleEdge r s,
      (rectangleDual r s).IsLink e (some f) (some g)) ↔
      Boundary.natManhattanDist (f.1.1, f.2.1) (g.1.1, g.2.1) = 1 := by
  constructor
  · rintro ⟨e, he⟩
    cases e with
    | horizontal e =>
        rw [rectangleDual_horizontal_isLink_some_some_iff] at he
        rcases he with ⟨hxf, hxg, hyf, hyg⟩ | ⟨hxg, hxf, hyg, hyf⟩
        · unfold Boundary.natManhattanDist Nat.dist
          have hxx : f.1.1 = g.1.1 := by
            rw [← hxf, ← hxg]
          omega
        · unfold Boundary.natManhattanDist Nat.dist
          have hxx : f.1.1 = g.1.1 := by
            rw [← hxf, ← hxg]
          omega
    | vertical e =>
        rw [rectangleDual_vertical_isLink_some_some_iff] at he
        rcases he with ⟨hyf, hyg, hxf, hxg⟩ | ⟨hyg, hyf, hxg, hxf⟩
        · unfold Boundary.natManhattanDist Nat.dist
          have hyy : f.2.1 = g.2.1 := by
            rw [← hyf, ← hyg]
          omega
        · unfold Boundary.natManhattanDist Nat.dist
          have hyy : f.2.1 = g.2.1 := by
            rw [← hyf, ← hyg]
          omega
  · intro hdist
    have hcases :
        (f.1.1 = g.1.1 ∧
          (f.2.1 + 1 = g.2.1 ∨ g.2.1 + 1 = f.2.1)) ∨
        (f.2.1 = g.2.1 ∧
          (f.1.1 + 1 = g.1.1 ∨ g.1.1 + 1 = f.1.1)) := by
      unfold Boundary.natManhattanDist Nat.dist at hdist
      omega
    rcases hcases with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · rcases hy with hfg | hgf
      · let e : HorizontalEdge r s :=
          ⟨f.1, ⟨g.2.1, by have := g.2.2; omega⟩⟩
        refine ⟨.horizontal e,
          (rectangleDual_horizontal_isLink_some_some_iff e f g).2 ?_⟩
        left
        refine ⟨rfl, ?_, ?_, rfl⟩
        · apply Fin.ext
          exact hx
        · exact hfg.symm
      · let e : HorizontalEdge r s :=
          ⟨g.1, ⟨f.2.1, by have := f.2.2; omega⟩⟩
        refine ⟨.horizontal e,
          (rectangleDual_horizontal_isLink_some_some_iff e f g).2 ?_⟩
        right
        refine ⟨rfl, ?_, ?_, rfl⟩
        · apply Fin.ext
          exact hx.symm
        · exact hgf.symm
    · rcases hx with hfg | hgf
      · let e : VerticalEdge r s :=
          ⟨⟨g.1.1, by have := g.1.2; omega⟩, f.2⟩
        refine ⟨.vertical e,
          (rectangleDual_vertical_isLink_some_some_iff e f g).2 ?_⟩
        left
        refine ⟨rfl, ?_, ?_, rfl⟩
        · apply Fin.ext
          exact hy
        · exact hfg.symm
      · let e : VerticalEdge r s :=
          ⟨⟨f.1.1, by have := f.1.2; omega⟩, g.2⟩
        refine ⟨.vertical e,
          (rectangleDual_vertical_isLink_some_some_iff e f g).2 ?_⟩
        right
        refine ⟨rfl, ?_, ?_, rfl⟩
        · apply Fin.ext
          exact hy.symm
        · exact hgf.symm
end SquareMaximality.Dual
