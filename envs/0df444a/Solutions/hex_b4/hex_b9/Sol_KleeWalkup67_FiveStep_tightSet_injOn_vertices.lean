-- Prove2me | solution 1 for KleeWalkup67.FiveStep.tightSet_injOn_vertices
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:15:14.58227+00:00
-- url     : https://prove2.me/submissions/cd3e4c46-5f77-443e-8fb7-795f43f9f7eb

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_12.hex_ef.Thm_Hirsch_vertex_tight_rows_span

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

/-- **The tight set determines the vertex.** Two vertices of an H-polyhedron with
the same set of tight rows coincide: their difference is orthogonal to every tight
normal, hence zero by `Hirsch.vertex_tight_rows_span`. -/
theorem tightSet_injOn_vertices_aux {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) :
    Set.InjOn (TightSet a b) (Set.extremePoints ℝ (Hirsch.Hpoly a b)) := by
  intro x hx y hy hxy
  have h : x - y = 0 := by
    refine Hirsch.vertex_tight_rows_span d n a b x hx (x - y) ?_
    intro j hj
    have hj' : j ∈ TightSet a b y := by
      rw [← hxy]
      exact hj
    have h1 : ⟪a j, x⟫ = b j := hj
    have h2 : ⟪a j, y⟫ = b j := hj'
    rw [inner_sub_right, h1, h2, sub_self]
  exact sub_eq_zero.mp h

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **The tight set determines the vertex.**  If two vertices of a facet presentation
lie on exactly the same facets, they are the same vertex. -/
theorem solution {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    Set.InjOn (KleeWalkup67.FiveStep.TightSet a b)
      (Set.extremePoints ℝ (Hirsch.Hpoly a b)) :=
  tightSet_injOn_vertices_aux a b