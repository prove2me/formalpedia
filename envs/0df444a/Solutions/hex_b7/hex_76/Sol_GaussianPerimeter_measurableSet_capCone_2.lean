-- Prove2me | solution 2 for GaussianPerimeter.measurableSet_capCone
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:57.247084+00:00
-- url     : https://prove2.me/submissions/b6c19be0-7b43-4113-80cb-bac0531c4268

module
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Definitions.hex_73.hex_e5.Def_GaussianPerimeter_Sphere
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Function
open scoped ENNReal Pointwise RealInnerProductSpace
open GaussianPerimeter
local notation "UnitSphere" E => Metric.sphere (0 : E) 1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E]
theorem solution (v : E) (t : ℝ) : MeasurableSet (capCone v t) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold capCone; first | fun_prop | continuity | measurability | simp_all | aesop)
