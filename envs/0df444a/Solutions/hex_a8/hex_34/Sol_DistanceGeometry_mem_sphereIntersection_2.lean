-- Prove2me | solution 2 for DistanceGeometry.mem_sphereIntersection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:40.661386+00:00
-- url     : https://prove2.me/submissions/b8027156-09a2-4dd3-88ad-4f0e5435463b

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
  exact Iff.rfl
