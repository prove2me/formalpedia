-- Prove2me | solution 3 for DistanceGeometry.mem_sphereIntersection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:54:52.273517+00:00
-- url     : https://prove2.me/submissions/2e2ae87c-28d7-46ae-ae15-78e1b76b81d1

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Basic
public import Definitions.hex_20.hex_ff.Def_LeanPool_DistanceGeometry_Trilateration
set_option autoImplicit true
@[expose] public section
public section
open DistanceGeometry
open scoped RealInnerProductSpace
open EuclideanGeometry Module Submodule
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P] [FiniteDimensional ℝ V]
  {ι : Type*} {c : ι → P} {r : ι → ℝ}
theorem solution {p : P} :
    p ∈ sphereIntersection c r ↔ ∀ i, dist p (c i) = r i := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold sphereIntersection; try unfold dist; first | tauto | simp_all | grind | aesop)
