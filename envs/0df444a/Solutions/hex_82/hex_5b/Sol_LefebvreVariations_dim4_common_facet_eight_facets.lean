-- Prove2me | solution 1 for LefebvreVariations.dim4_common_facet_eight_facets
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T17:39:53.950083+00:00
-- url     : https://prove2.me/submissions/487eb4d4-2b80-407a-b88f-552cc6fe917e

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_0e.hex_bb.Def_SantosHirsch_Counter_Setting
import Theorems.hex_90.hex_85.Thm_Hirsch_facet_reduction
import Theorems.hex_45.hex_37.Thm_Hirsch_dimension_three_bound

open scoped RealInnerProductSpace

/-- **Common-facet case of `H(8,4) ≤ 4`.** If two vertices of a bounded 4-polytope
with 8 facets lie on a common facet, they are at graph distance at most 4: the
facet is a 3-polytope with 7 facets, so by the 3-dimensional Hirsch bound
(`Hirsch.dimension_three_bound`, `n - d = 7 - 3 = 4`) its vertices are joined by a
walk of 4 steps inside the facet, and edges of a facet are edges of the polytope
(`Hirsch.facet_reduction`). Reduction, not new mathematics: both inputs are Proved
platform theorems. -/
theorem solution (a : Fin 8 → EuclideanSpace ℝ (Fin 4)) (b : Fin 8 → ℝ)
    (u v : EuclideanSpace ℝ (Fin 4))
    (hfp : SantosHirsch.Counter.IsFacetPresentation a b)
    (hbd : Bornology.IsBounded (Hirsch.Hpoly a b))
    (hu : u ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (hcomm : ∃ i, ⟪a i, u⟫ = b i ∧ ⟪a i, v⟫ = b i) :
    Hirsch.Reach (Hirsch.Hpoly a b) 4 u v := by
  classical
  obtain ⟨i, hiu, hiv⟩ := hcomm
  -- the facet normal is nonzero: an irredundant row cannot be `0 ≤ b`
  have hai : a i ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hfp.2 i
    obtain ⟨y, hy⟩ := hfp.1
    have hy' : y ∈ Hirsch.Hpoly a b := interior_subset hy
    have h1 : ⟪a i, y⟫ ≤ b i := hy' i
    rw [h0] at h1 hx
    simp only [inner_zero_left] at h1 hx
    linarith
  -- the 3-dimensional Hirsch bound on the facet: a bounded 3-polytope with 7
  -- inequalities has diameter at most 7 - 3 = 4
  have IH : ∀ (a' : Fin 7 → EuclideanSpace ℝ (Fin (4 - 1))) (b' : Fin 7 → ℝ),
      Bornology.IsBounded (Hirsch.Hpoly a' b') → Hirsch.DiamLE (Hirsch.Hpoly a' b') 4 := by
    intro a' b' hbd'
    by_cases hne : (Hirsch.Hpoly a' b').Nonempty
    · have h := Hirsch.dimension_three_bound 3 7 (by norm_num) a' b' hne hbd'
      simpa using h
    · intro u' hu' v' hv'
      exact absurd ⟨u', extremePoints_subset hu'⟩ hne
  -- vertices of the polytope lying on the facet are vertices of the facet
  set F : Set (EuclideanSpace ℝ (Fin 4)) :=
    {x | x ∈ Hirsch.Hpoly a b ∧ ⟪a i, x⟫ = b i} with hF
  have hFsub : F ⊆ Hirsch.Hpoly a b := fun x hx => hx.1
  have hmono : F ∩ Set.extremePoints ℝ (Hirsch.Hpoly a b) ⊆ Set.extremePoints ℝ F :=
    inter_extremePoints_subset_extremePoints_of_subset hFsub
  have hfu : u ∈ Set.extremePoints ℝ F :=
    hmono ⟨⟨extremePoints_subset hu, hiu⟩, hu⟩
  have hfv : v ∈ Set.extremePoints ℝ F :=
    hmono ⟨⟨extremePoints_subset hv, hiv⟩, hv⟩
  -- transfer the walk from the facet to the polytope
  obtain ⟨w, hw0, hw4, hstep⟩ :=
    Hirsch.facet_reduction 4 7 a b i hai hbd 4 IH u v hfu hfv
  exact ⟨w, hw0, hw4, hstep⟩