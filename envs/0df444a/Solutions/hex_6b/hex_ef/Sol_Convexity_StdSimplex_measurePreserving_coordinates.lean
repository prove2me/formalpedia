-- Prove2me | solution 1 for Convexity.StdSimplex.measurePreserving_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:47:58.860278+00:00
-- url     : https://prove2.me/submissions/0f92550e-e87d-4764-95bc-dc0ecf794f22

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
theorem _root_.solution :
    MeasurePreserving coordinates (coordinateMeasure (ι := ι))
      (stdSimplexMeasure.restrict (coordinateSet ℝ ι)) :=
  ⟨measurableEmbedding_coordinates.measurable, map_coordinates_coordinateMeasure⟩
end Convexity.StdSimplex
