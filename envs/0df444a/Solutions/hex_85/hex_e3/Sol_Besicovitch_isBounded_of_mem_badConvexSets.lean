-- Prove2me | solution 1 for Besicovitch.isBounded_of_mem_badConvexSets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:21.28698+00:00
-- url     : https://prove2.me/submissions/bfaf89fe-f920-4a53-8bde-590d368fd852

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
public import Definitions.hex_f3.hex_d2.Def_Besicovitch_Rectifiability_Selection
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Theorems.hex_f8.hex_6d.Thm_Besicovitch_mem_badConvexSets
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
theorem _root_.solution {mu : Measure E}
    {F V : Set E} {alpha : ℝ} (halpha : 0 < alpha)
    (hV : V ∈ badConvexSets mu F alpha) : IsBounded V := by
  rcases hV with ⟨_, _, _, hleakage⟩
  rw [Metric.isBounded_iff_ediam_ne_top]
  intro htop
  have hcoefficient : ENNReal.ofReal alpha ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 halpha
  have hproduct : ENNReal.ofReal alpha * Metric.ediam V = ∞ := by
    simp [htop, hcoefficient]
  rw [hproduct] at hleakage
  exact (not_lt_of_ge le_top) hleakage
end Besicovitch
