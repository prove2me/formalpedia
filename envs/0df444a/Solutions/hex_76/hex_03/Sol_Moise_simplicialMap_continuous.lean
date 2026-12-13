-- Prove2me | solution 1 for Moise.simplicialMap_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T23:26:59.336542+00:00
-- url     : https://prove2.me/submissions/98c53bc6-5579-43c5-bd48-83eb6cfaee31

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex

open Moise

theorem solution {n m : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (f : K₁.polyhedron → K₂.polyhedron)
    (hf : IsSimplicialMap K₁ K₂ f) :
    Continuous f := by
  have hlf : LocallyFinite (fun σ : K₁.simplices => (Subtype.val : K₁.polyhedron → _) ⁻¹' σ.1.carrier) :=
    LocallyFinite.preimage_continuous K₁.locallyFinite continuous_subtype_val
  refine hlf.continuous ?_ ?_ ?_
  · apply Set.eq_univ_of_forall
    intro x
    have := x.2
    simp only [EuclideanComplex.polyhedron, Set.mem_iUnion] at this
    obtain ⟨σ, hσ, hx⟩ := this
    exact Set.mem_iUnion.2 ⟨⟨σ, hσ⟩, hx⟩
  · intro σ
    exact (σ.1.vertices.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val
  · intro σ
    obtain ⟨τ, _, A, _, hA⟩ := hf σ.1 σ.2
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have hc : ContinuousOn (fun x : K₁.polyhedron => A x.1) (Subtype.val ⁻¹' σ.1.carrier) :=
      (A.continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn
    refine hc.congr ?_
    intro x hx
    exact hA x hx
