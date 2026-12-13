-- Prove2me | solution 2 for GaussianPerimeter.measurableSet_strictFacet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:31.066985+00:00
-- url     : https://prove2.me/submissions/feb078ee-18d3-4479-b7ec-9c721c8dca59

module
public import Definitions.hex_2b.hex_03.Def_GaussianPerimeter_Definitions
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Definitions.hex_bd.hex_73.Def_GaussianPerimeter_Geometry
set_option autoImplicit true
@[expose] public section
public section
open Function Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal InnerProductSpace RealInnerProductSpace Function
open GaussianPerimeter
local notation "Euc" k => EuclideanSpace ℝ (Fin k)
variable {k : ℕ} {ι : Type*}
theorem solution [Countable ι] (u : ι → Euc (k + 1)) (ρ : ℝ) (i : ι) :
    MeasurableSet (strictFacet u ρ i) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold strictFacet; first | fun_prop | continuity | measurability | simp_all | aesop)
