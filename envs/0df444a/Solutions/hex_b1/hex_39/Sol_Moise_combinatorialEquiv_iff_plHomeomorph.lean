-- Prove2me | solution 1 for Moise.combinatorialEquiv_iff_plHomeomorph
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T19:37:54.675479+00:00
-- url     : https://prove2.me/submissions/9a13e9c1-0048-477b-9d90-f5e0b71247ef

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra

open Moise

/-- If a simplex's barycenter lies in a face `ρ` of `τ`, then `ρ` has the same vertices as `τ`. -/
private lemma eq_of_centroid_mem_face {m : ℕ} (τ ρ : Simplex m)
    (hface : ρ.IsFace τ)
    (hmem : τ.vertices.centroid ℝ id ∈ ρ.carrier) :
    ρ.vertices = τ.vertices := by
  classical
  have hconv := (Finset.mem_convexHull' (R := ℝ) (s := ρ.vertices)
    (x := τ.vertices.centroid ℝ id)).mp hmem
  rcases hconv with ⟨w, _, hw_sum, hw_pt⟩
  have hcard_pos : (0 : ℝ) < (τ.vertices.card : ℝ) :=
    Nat.cast_pos.mpr τ.nonempty.card_pos
  have hcard_ne : (τ.vertices.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hcent : τ.vertices.centroid ℝ id =
      ∑ y ∈ τ.vertices, (τ.vertices.card : ℝ)⁻¹ • y := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination]
    · rfl
    · simp [Finset.centroidWeights, mul_inv_cancel₀ hcard_ne]
  let w' : τ.vertices → ℝ := fun y =>
    (if y.1 ∈ ρ.vertices then w y.1 else 0) - (τ.vertices.card : ℝ)⁻¹
  have hw'_sum : ∑ y : τ.vertices, w' y = 0 := by
    simp only [w', Finset.sum_sub_distrib]
    have h1 : (∑ y : τ.vertices, if y.1 ∈ ρ.vertices then w y.1 else 0) =
        ∑ y ∈ ρ.vertices, w y := by
      have hcoe : (∑ y : τ.vertices, if y.1 ∈ ρ.vertices then w y.1 else 0) =
          ∑ y ∈ τ.vertices, if y ∈ ρ.vertices then w y else 0 :=
        Finset.sum_coe_sort τ.vertices (fun y => if y ∈ ρ.vertices then w y else 0)
      rw [hcoe, ← Finset.sum_filter (p := fun y => y ∈ ρ.vertices)]
      congr 1
      ext y
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hy => hface hy
    have h2 : (∑ _y : τ.vertices, (τ.vertices.card : ℝ)⁻¹) = 1 := by
      simp [Finset.sum_const, mul_inv_cancel₀ hcard_ne]
    rw [h1, hw_sum, h2, sub_self]
  have hw'_pt : ∑ y : τ.vertices, w' y • (y : EuclideanSpace ℝ (Fin m)) = 0 := by
    simp only [w', sub_smul, Finset.sum_sub_distrib]
    have h1 : (∑ y : τ.vertices,
        (if y.1 ∈ ρ.vertices then w y.1 else 0) • (y : EuclideanSpace ℝ (Fin m))) =
        ∑ y ∈ ρ.vertices, w y • y := by
      have hcoe : (∑ y : τ.vertices,
          (if y.1 ∈ ρ.vertices then w y.1 else 0) • (y : EuclideanSpace ℝ (Fin m))) =
          ∑ y ∈ τ.vertices, (if y ∈ ρ.vertices then w y else 0) • y :=
        Finset.sum_coe_sort τ.vertices (fun y => (if y ∈ ρ.vertices then w y else 0) • y)
      rw [hcoe]
      have : ∑ y ∈ τ.vertices, (if y ∈ ρ.vertices then w y else 0) • y =
          ∑ y ∈ τ.vertices.filter (· ∈ ρ.vertices), w y • y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      rw [this]
      congr 1
      ext y
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hy => hface hy
    have h2 : (∑ y : τ.vertices, (τ.vertices.card : ℝ)⁻¹ • (y : EuclideanSpace ℝ (Fin m))) =
        τ.vertices.centroid ℝ id := by
      rw [hcent]
      exact Finset.sum_coe_sort τ.vertices (fun y => (τ.vertices.card : ℝ)⁻¹ • y)
    rw [h1, hw_pt, h2, sub_self]
  have hw'_zero : ∀ y : τ.vertices, w' y = 0 := fun y =>
    τ.affineIndep.eq_zero_of_sum_eq_zero hw'_sum hw'_pt y (Finset.mem_univ y)
  refine Finset.Subset.antisymm hface ?_
  intro y hy
  have hy0 := hw'_zero ⟨y, hy⟩
  dsimp [w'] at hy0
  by_contra hy_not
  simp only [hy_not, ↓reduceIte, zero_sub, neg_eq_zero] at hy0
  exact hcard_ne (inv_eq_zero.mp hy0)

/-- An affinely independent nonempty family extends to an affine map taking prescribed values. -/
private lemma exists_affineMap_of_affineIndependent {n m : ℕ}
    {ι : Type*} [Nonempty ι]
    {p : ι → EuclideanSpace ℝ (Fin m)} (hp : AffineIndependent ℝ p)
    (q : ι → EuclideanSpace ℝ (Fin n)) :
    ∃ B : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ i, B (p i) = q i := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let v : {i : ι // i ≠ i₀} → EuclideanSpace ℝ (Fin m) := fun i => p i.1 -ᵥ p i₀
  have hli : LinearIndependent ℝ v :=
    (affineIndependent_iff_linearIndependent_vsub ℝ p i₀).mp hp
  let b := Module.Basis.span hli
  let L₀ : Submodule.span ℝ (Set.range v) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    b.constr ℝ (fun i => q i.1 -ᵥ q i₀)
  obtain ⟨L, hL⟩ := LinearMap.exists_extend L₀
  refine ⟨⟨fun y => L (y - p i₀) + q i₀, L, fun x y => by
    simp only [vadd_eq_add, map_add, add_sub_assoc]
    abel⟩, fun i => ?_⟩
  by_cases hi : i = i₀
  · subst hi
    simp
  · have hmem : p i -ᵥ p i₀ ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have hL_eq : L (p i - p i₀) = L₀ ⟨p i -ᵥ p i₀, hmem⟩ :=
      LinearMap.congr_fun hL ⟨p i -ᵥ p i₀, hmem⟩
    have hb_eq : (⟨p i -ᵥ p i₀, hmem⟩ : Submodule.span ℝ (Set.range v)) = b ⟨i, hi⟩ := by
      ext
      simp [b, Module.Basis.span_apply, v]
    dsimp only [AffineMap.coe_mk]
    rw [hL_eq, hb_eq, Module.Basis.constr_basis]
    simp [vsub_eq_sub]

/-- A simplicial bijection between polyhedra of Euclidean complexes has a simplicial inverse. -/
private lemma isSimplicialMap_symm_of_equiv {n m : ℕ}
    (K₁' : EuclideanComplex n) (K₂' : EuclideanComplex m)
    (f : K₁'.polyhedron ≃ K₂'.polyhedron)
    (hf : IsSimplicialMap K₁' K₂' f) :
    IsSimplicialMap K₂' K₁' f.symm := by
  classical
  intro τ hτK
  let b := τ.vertices.centroid ℝ id
  have hb_car : b ∈ τ.carrier := Finset.centroid_mem_convexHull τ.vertices τ.nonempty
  let y₀ : K₂'.polyhedron := ⟨b, Set.mem_biUnion hτK hb_car⟩
  let x₀ := f.symm y₀
  obtain ⟨σ, hσK, hx₀⟩ := Set.mem_iUnion₂.mp x₀.2
  obtain ⟨τ₀, hτ₀K, A, hAv, hAf⟩ := hf σ hσK

  -- The image of σ is a face of τ₀ containing the barycenter of τ.
  have hImageFace : σ.vertices.image A ⊆ τ₀.vertices := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact hAv v hv
  let imageInclusion : (σ.vertices.image A) ↪ τ₀.vertices :=
    ⟨fun w => ⟨w.1, hImageFace w.2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun w : τ₀.vertices => w.1) h)⟩
  let imageSimplex : Simplex m :=
    ⟨σ.vertices.image A, σ.nonempty.image A, τ₀.affineIndep.comp_embedding imageInclusion⟩
  have hImageK : imageSimplex ∈ K₂'.simplices := K₂'.face_closed hτ₀K hImageFace
  have hImageCarrier : imageSimplex.carrier = A '' σ.carrier := by
    change convexHull ℝ (↑(σ.vertices.image A) : Set _) = A '' convexHull ℝ (↑σ.vertices : Set _)
    rw [Finset.coe_image, AffineMap.image_convexHull]
  have hb_image : b ∈ imageSimplex.carrier := by
    rw [hImageCarrier]
    refine ⟨x₀.1, hx₀, ?_⟩
    rw [← hAf x₀ hx₀]
    exact congrArg Subtype.val (f.apply_symm_apply y₀)
  obtain ⟨ρ, _, hρ_image, hρ_τ, hρ_carrier⟩ :=
    K₂'.inter_face hImageK hτK ⟨b, hb_image, hb_car⟩
  have hb_ρ : b ∈ ρ.carrier := by
    rw [hρ_carrier]
    exact ⟨hb_image, hb_car⟩
  have hρ_eq := eq_of_centroid_mem_face τ ρ hρ_τ hb_ρ
  have hτ_sub_image : τ.vertices ⊆ σ.vertices.image A := by
    rw [← hρ_eq]
    exact hρ_image

  -- Take the face of σ consisting of the vertices mapped into τ.
  let verts := σ.vertices.filter (fun v => A v ∈ τ.vertices)
  have hverts_subset : verts ⊆ σ.vertices := Finset.filter_subset _ _
  have hverts_image : verts.image A = τ.vertices := by
    ext w
    simp only [verts, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩
      exact hv
    · intro hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hτ_sub_image hw)
      exact ⟨v, ⟨hv, hw⟩, rfl⟩
  have hverts_nonempty : verts.Nonempty := by
    apply Finset.Nonempty.of_image (f := A)
    rw [hverts_image]
    exact τ.nonempty
  let faceInclusion : verts ↪ σ.vertices :=
    ⟨fun v => ⟨v.1, hverts_subset v.2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun v : σ.vertices => v.1) h)⟩
  let σ' : Simplex n := ⟨verts, hverts_nonempty, σ.affineIndep.comp_embedding faceInclusion⟩
  have hσ'K : σ' ∈ K₁'.simplices := K₁'.face_closed hσK hverts_subset
  have hτ_carrier : τ.carrier = A '' σ'.carrier := by
    change convexHull ℝ (↑τ.vertices : Set _) = A '' convexHull ℝ (↑verts : Set _)
    rw [← hverts_image, Finset.coe_image, AffineMap.image_convexHull]
  have hcarrier_subset : σ'.carrier ⊆ σ.carrier := convexHull_mono hverts_subset
  let vertexPoint (w : τ.vertices) : K₂'.polyhedron :=
    ⟨w.1, Set.mem_biUnion hτK (subset_convexHull ℝ _ w.2)⟩
  have hf_symm_at {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ σ.carrier)
      (y : K₂'.polyhedron) (hAx : A x = y.1) : (f.symm y).1 = x := by
    let x' : K₁'.polyhedron := ⟨x, Set.mem_biUnion hσK hx⟩
    have hfx : f x' = y := Subtype.ext ((hAf x' hx).trans hAx)
    rw [← hfx, f.symm_apply_apply]
  have : Nonempty τ.vertices := τ.nonempty.to_subtype
  obtain ⟨B, hB⟩ := exists_affineMap_of_affineIndependent τ.affineIndep
    (fun w => (f.symm (vertexPoint w)).1)
  refine ⟨σ', hσ'K, B, ?_, ?_⟩
  · intro w hw
    have hw_image : w ∈ verts.image A := by rwa [hverts_image]
    obtain ⟨v, hv, hAvw⟩ := Finset.mem_image.mp hw_image
    rw [hB ⟨w, hw⟩,
      hf_symm_at (subset_convexHull ℝ _ (hverts_subset hv)) (vertexPoint ⟨w, hw⟩) hAvw]
    exact hv
  · intro y hy
    rw [hτ_carrier] at hy
    obtain ⟨x, hx, hAx⟩ := hy
    have hAgree : Set.EqOn (B.comp A) (AffineMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (σ'.vertices : Set (EuclideanSpace ℝ (Fin n))) := by
      intro v hv
      have hv' : v ∈ verts := hv
      have hAvτ : A v ∈ τ.vertices := (Finset.mem_filter.mp hv').2
      change B (A v) = v
      rw [hB ⟨A v, hAvτ⟩]
      exact hf_symm_at (subset_convexHull ℝ _ (hverts_subset hv')) (vertexPoint ⟨A v, hAvτ⟩) rfl
    rw [hf_symm_at (hcarrier_subset hx) y hAx, ← hAx]
    exact (AffineMap.eqOn_affineSpan hAgree (convexHull_subset_affineSpan _ hx)).symm

theorem solution {n m : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (_h₁ : K₁.IsFinite) (_h₂ : K₂.IsFinite) :
    IsCombinatoriallyEquivalent K₁ K₂ ↔
      ∃ f : K₁.polyhedron ≃ₜ K₂.polyhedron, IsPLHomeomorph K₁ K₂ f := by
  constructor
  · rintro ⟨K₁', K₂', h₁', h₂', f', hf', _⟩
    let e₁ : K₁.polyhedron ≃ₜ K₁'.polyhedron := Homeomorph.setCongr h₁'.1.symm
    let e₂ : K₂'.polyhedron ≃ₜ K₂.polyhedron := Homeomorph.setCongr h₂'.1
    refine ⟨(e₁.trans f').trans e₂, (e₁.trans f').trans e₂ |>.continuous,
      K₁', K₂', h₁', h₂', ?_⟩
    simpa [IsSimplicialMap, e₁, e₂, Homeomorph.setCongr, Equiv.setCongr, Equiv.subtypeEquivProp] using hf'
  · rintro ⟨f, _, K₁', K₂', h₁', h₂', hf'⟩
    let e₁ : K₁'.polyhedron ≃ₜ K₁.polyhedron := Homeomorph.setCongr h₁'.1
    let e₂ : K₂.polyhedron ≃ₜ K₂'.polyhedron := Homeomorph.setCongr h₂'.1.symm
    let f' : K₁'.polyhedron ≃ₜ K₂'.polyhedron := (e₁.trans f).trans e₂
    have hf'' : IsSimplicialMap K₁' K₂' f' := by
      simpa [IsSimplicialMap, f', e₁, e₂, Homeomorph.setCongr, Equiv.setCongr, Equiv.subtypeEquivProp] using hf'
    exact ⟨K₁', K₂', h₁', h₂', f', hf'', isSimplicialMap_symm_of_equiv K₁' K₂' f'.toEquiv hf''⟩
