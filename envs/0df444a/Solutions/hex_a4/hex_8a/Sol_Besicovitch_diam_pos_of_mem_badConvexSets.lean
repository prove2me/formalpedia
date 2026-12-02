-- Prove2me | solution 1 for Besicovitch.diam_pos_of_mem_badConvexSets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:07:33.188221+00:00
-- url     : https://prove2.me/submissions/3a027af5-801a-4559-a945-30fb9762868f

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
public import Definitions.hex_f3.hex_d2.Def_Besicovitch_Rectifiability_Selection
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Theorems.hex_f8.hex_6d.Thm_Besicovitch_mem_badConvexSets
public import Theorems.hex_85.hex_e3.Thm_Besicovitch_isBounded_of_mem_badConvexSets
attribute [local simp] Besicovitch.mem_badConvexSets

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
namespace Besicovitch
theorem _root_.solution [Nontrivial E] {mu : Measure E}
    {F V : Set E} {alpha : ℝ} (halpha : 0 < alpha)
    (hV : V ∈ badConvexSets mu F alpha) : 0 < Metric.diam V := by
  have hV_nonempty : V.Nonempty := hV.2.2.1.mono inter_subset_left
  obtain ⟨x, hx⟩ := hV_nonempty
  obtain ⟨y, hy, hyx⟩ :=
    preperfect_iff_nhds.mp hV.1.preperfect x hx univ (by simp)
  exact Metric.diam_pos (nontrivial_of_mem_mem_ne hx hy.2 hyx.symm)
    (isBounded_of_mem_badConvexSets halpha hV)
end Besicovitch
