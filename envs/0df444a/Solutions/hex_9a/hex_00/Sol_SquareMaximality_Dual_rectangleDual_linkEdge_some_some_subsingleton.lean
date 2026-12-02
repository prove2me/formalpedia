-- Prove2me | solution 1 for SquareMaximality.Dual.rectangleDual_linkEdge_some_some_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:48:54.907461+00:00
-- url     : https://prove2.me/submissions/0ace41fe-72f0-4376-848f-e3e1ea53b05c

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
    Subsingleton ((rectangleDual r s).LinkEdge (some f) (some g)) := by
  constructor
  rintro ⟨e, he⟩ ⟨e', he'⟩
  cases e with
  | horizontal e =>
      rw [rectangleDual_horizontal_isLink_some_some_iff] at he
      cases e' with
      | horizontal e' =>
          rw [rectangleDual_horizontal_isLink_some_some_iff] at he'
          rcases he with he | he <;> rcases he' with he' | he'
          · apply Subtype.ext
            apply congrArg RectangleEdge.horizontal
            apply horizontalEdge_ext
            · exact he.1.trans he'.1.symm
            · apply Fin.ext
              exact he.2.2.2.trans he'.2.2.2.symm
          · exfalso
            have hfg : f.2.1 + 1 = g.2.1 := he.2.2.1.symm.trans he.2.2.2
            have hgf : g.2.1 + 1 = f.2.1 := he'.2.2.1.symm.trans he'.2.2.2
            omega
          · exfalso
            have hgf : g.2.1 + 1 = f.2.1 := he.2.2.1.symm.trans he.2.2.2
            have hfg : f.2.1 + 1 = g.2.1 := he'.2.2.1.symm.trans he'.2.2.2
            omega
          · apply Subtype.ext
            apply congrArg RectangleEdge.horizontal
            apply horizontalEdge_ext
            · exact he.1.trans he'.1.symm
            · apply Fin.ext
              exact he.2.2.2.trans he'.2.2.2.symm
      | vertical e' =>
          rw [rectangleDual_vertical_isLink_some_some_iff] at he'
          exfalso
          rcases he with ⟨hxf, hxg, hyf, hyg⟩ | ⟨hxg, hxf, hyg, hyf⟩ <;>
            rcases he' with ⟨hyf', hyg', hxf', hxg'⟩ |
              ⟨hyg', hyf', hxg', hxf'⟩
          all_goals
            have hxx : f.1.1 = g.1.1 := by rw [← hxf, ← hxg]
            have hyy : f.2.1 = g.2.1 := by rw [← hyf', ← hyg']
            omega
  | vertical e =>
      rw [rectangleDual_vertical_isLink_some_some_iff] at he
      cases e' with
      | horizontal e' =>
          rw [rectangleDual_horizontal_isLink_some_some_iff] at he'
          exfalso
          rcases he with ⟨hyf, hyg, hxf, hxg⟩ | ⟨hyg, hyf, hxg, hxf⟩ <;>
            rcases he' with ⟨hxf', hxg', hyf', hyg'⟩ |
              ⟨hxg', hxf', hyg', hyf'⟩
          all_goals
            have hxx : f.1.1 = g.1.1 := by rw [← hxf', ← hxg']
            have hyy : f.2.1 = g.2.1 := by rw [← hyf, ← hyg]
            omega
      | vertical e' =>
          rw [rectangleDual_vertical_isLink_some_some_iff] at he'
          rcases he with he | he <;> rcases he' with he' | he'
          · apply Subtype.ext
            apply congrArg RectangleEdge.vertical
            apply verticalEdge_ext
            · apply Fin.ext
              exact he.2.2.2.trans he'.2.2.2.symm
            · exact he.1.trans he'.1.symm
          · exfalso
            have hfg : f.1.1 + 1 = g.1.1 := he.2.2.1.symm.trans he.2.2.2
            have hgf : g.1.1 + 1 = f.1.1 := he'.2.2.1.symm.trans he'.2.2.2
            omega
          · exfalso
            have hgf : g.1.1 + 1 = f.1.1 := he.2.2.1.symm.trans he.2.2.2
            have hfg : f.1.1 + 1 = g.1.1 := he'.2.2.1.symm.trans he'.2.2.2
            omega
          · apply Subtype.ext
            apply congrArg RectangleEdge.vertical
            apply verticalEdge_ext
            · apply Fin.ext
              exact he.2.2.2.trans he'.2.2.2.symm
            · exact he.1.trans he'.1.symm
end SquareMaximality.Dual
