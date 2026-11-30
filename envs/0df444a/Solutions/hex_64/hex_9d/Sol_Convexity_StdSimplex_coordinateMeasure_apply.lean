-- Prove2me | solution 1 for Convexity.StdSimplex.coordinateMeasure_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:48:54.977944+00:00
-- url     : https://prove2.me/submissions/894b34f1-4aef-48fc-9b02-066f08c8d286

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
public import Theorems.hex_bd.hex_6d.Thm_Convexity_StdSimplex_measurableEmbedding_coordinates


set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
public section
noncomputable section
open Convexity Convexity.StdSimplex
variable {ι : Type*} [Fintype ι]
namespace Convexity.StdSimplex
theorem _root_.solution (s : Set (StdSimplex ℝ ι)) :
    coordinateMeasure s = stdSimplexMeasure (coordinates '' s) :=
  measurableEmbedding_coordinates.comap_apply _ _
end Convexity.StdSimplex
