-- Prove2me | solution 1 for Moise.isPLMap_comp_finite
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:54:28.678627+00:00
-- url     : https://prove2.me/submissions/f7cffd0a-ba3a-4ee2-b95e-9d77f299d9a6

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Topology
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Theorems.hex_9c.hex_a2.Thm_Moise_common_subdivision_of_eq_polyhedron
import Theorems.hex_4a.hex_80.Thm_Moise_isPLMap_of_affine_on_subdivision_finite
import Theorems.hex_d6.hex_b7.Thm_Moise_exists_subdivision_mapsTo_simplices

open Moise

/-- The polyhedron of a finite Euclidean complex is compact. -/
private lemma polyhedron_isCompact {n : ℕ} (K : EuclideanComplex n) (hK : K.IsFinite) :
    IsCompact K.polyhedron :=
  hK.isCompact_biUnion fun σ _ => by
    unfold Simplex.carrier; exact σ.vertices.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- Every simplex of a complex lies in its polyhedron. -/
private lemma carrier_subset_polyhedron {n : ℕ} (K : EuclideanComplex n) {σ : Simplex n}
    (hσ : σ ∈ K.simplices) : σ.carrier ⊆ K.polyhedron := fun _ hx =>
  Set.mem_biUnion hσ hx

/-- A subdivision of a finite Euclidean complex is finite (compactness + local finiteness). -/
private lemma isFinite_of_isSubdivision {n : ℕ} {K' K : EuclideanComplex n}
    (hK : K.IsFinite) (h : K'.IsSubdivision K) : K'.IsFinite := by
  have hcpt : IsCompact K.polyhedron := polyhedron_isCompact K hK
  have hfin := K'.locallyFinite.finite_nonempty_inter_compact hcpt
  have huniv : {i : K'.simplices | (i.1.carrier ∩ K.polyhedron).Nonempty} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨v, hv⟩ := i.1.nonempty
    have hvc : v ∈ i.1.carrier := subset_convexHull ℝ _ hv
    refine ⟨v, hvc, ?_⟩
    rw [← h.1]
    exact carrier_subset_polyhedron K' i.2 hvc
  rw [huniv] at hfin
  have : Finite K'.simplices := Set.finite_univ_iff.mp hfin
  exact Set.toFinite _

theorem solution {n m k : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m) (K₃ : EuclideanComplex k)
    (h₁ : K₁.IsFinite) (h₂ : K₂.IsFinite) (h₃ : K₃.IsFinite)
    (f : K₁.polyhedron → K₂.polyhedron) (g : K₂.polyhedron → K₃.polyhedron)
    (hf : IsPLMap K₁ K₂ f) (hg : IsPLMap K₂ K₃ g) :
    IsPLMap K₁ K₃ (g ∘ f) := by
  classical
  obtain ⟨hfc, K₁', K₂', hs₁, hs₂, hfs⟩ := hf
  obtain ⟨hgc, K₂'', K₃'', hs₂', hs₃, hgs⟩ := hg
  have hfin₁' : K₁'.IsFinite := isFinite_of_isSubdivision h₁ hs₁
  have hfin₂' : K₂'.IsFinite := isFinite_of_isSubdivision h₂ hs₂
  have hfin₂'' : K₂''.IsFinite := isFinite_of_isSubdivision h₂ hs₂'
  -- common subdivision of the two subdivisions of `K₂`
  obtain ⟨L, hLfin, hL', hL''⟩ :=
    common_subdivision_of_eq_polyhedron K₂' K₂'' hfin₂' hfin₂'' (hs₂.1.trans hs₂'.1.symm)
  -- extend `f` to a total function on `ℝⁿ`
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun x =>
    if hx : x ∈ K₁.polyhedron then (f ⟨x, hx⟩).1 else 0
  have hFeq : ∀ x : K₁.polyhedron, F x.1 = (f x).1 := fun x => by
    simp only [F, dif_pos x.2]
  -- `F` is affine on every simplex of `K₁'`
  have hFaff : ∀ σ ∈ K₁'.simplices,
      ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m),
        ∀ x ∈ σ.carrier, F x = A x := by
    intro σ hσ
    obtain ⟨τ, _, A, _, hA⟩ := hfs σ hσ
    refine ⟨A, fun x hx => ?_⟩
    have hx' : x ∈ K₁'.polyhedron := carrier_subset_polyhedron K₁' hσ hx
    have := hA ⟨x, hx'⟩ hx
    rw [← this]
    simp only [F, dif_pos (hs₁.1.subset hx')]
  have hFmaps : ∀ x ∈ K₁'.polyhedron, F x ∈ L.polyhedron := by
    intro x hx
    have hx1 : x ∈ K₁.polyhedron := hs₁.1.subset hx
    have := hFeq ⟨x, hx1⟩
    simp only at this
    rw [this, hL'.1, hs₂.1]
    exact (f ⟨x, hx1⟩).2
  obtain ⟨M, _, hM, hMτ⟩ :=
    exists_subdivision_mapsTo_simplices K₁' hfin₁' L hLfin F hFaff hFmaps
  have hMK₁ : M.IsSubdivision K₁ := by
    refine ⟨hM.1.trans hs₁.1, fun ρ hρ => ?_⟩
    obtain ⟨σ', hσ', hρσ'⟩ := hM.2 ρ hρ
    obtain ⟨σ, hσ, hσ'σ⟩ := hs₁.2 σ' hσ'
    exact ⟨σ, hσ, hρσ'.trans hσ'σ⟩
  refine isPLMap_of_affine_on_subdivision_finite K₁ K₃ h₁ h₃ (g ∘ f) (hgc.comp hfc) M hMK₁ ?_
  intro ρ hρ
  obtain ⟨σ', hσ', hρσ'⟩ := hM.2 ρ hρ
  obtain ⟨A, hA⟩ := hFaff σ' hσ'
  obtain ⟨lam, hlam, hFlam⟩ := hMτ ρ hρ
  obtain ⟨κ, hκ, hlamκ⟩ := hL''.2 lam hlam
  obtain ⟨τ, _, B, _, hB⟩ := hgs κ hκ
  refine ⟨B.comp A, fun x hx => ?_⟩
  have hfx : (f x).1 = A x.1 := by rw [← hFeq x]; exact hA x.1 (hρσ' hx)
  have hfxκ : (f x).1 ∈ κ.carrier := by rw [← hFeq x]; exact hlamκ (hFlam x.1 hx)
  have hfx'' : (f x).1 ∈ K₂''.polyhedron := carrier_subset_polyhedron K₂'' hκ hfxκ
  have := hB ⟨(f x).1, hfx''⟩ hfxκ
  simp only [Function.comp_apply, AffineMap.coe_comp]
  rw [← hfx]
  exact this
