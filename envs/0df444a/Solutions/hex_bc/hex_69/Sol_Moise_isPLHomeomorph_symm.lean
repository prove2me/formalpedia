-- Prove2me | solution 1 for Moise.isPLHomeomorph_symm
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T18:54:05.790307+00:00
-- url     : https://prove2.me/submissions/134d763b-535d-47e2-856a-8a00ac521d6a

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex

open Moise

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

private lemma exists_affineMap_of_affineIndependent {n m : ℕ}
    {ι : Type*} [Fintype ι] [Nonempty ι]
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

theorem solution {n m : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (f : K₁.polyhedron ≃ₜ K₂.polyhedron)
    (hf : IsPLHomeomorph K₁ K₂ f) :
    IsPLHomeomorph K₂ K₁ f.symm := by
  classical
  rcases hf with ⟨_, K₁', K₂', h₁, h₂, hsimp⟩
  refine ⟨f.continuous_symm, K₂', K₁', h₂, h₁, ?_⟩
  let f' : K₁'.polyhedron → K₂'.polyhedron := fun x =>
    ⟨(f ⟨x.1, h₁.1.subset x.2⟩).1, h₂.1.symm.subset (f ⟨x.1, h₁.1.subset x.2⟩).2⟩
  let g' : K₂'.polyhedron → K₁'.polyhedron := fun y =>
    ⟨(f.symm ⟨y.1, h₂.1.subset y.2⟩).1, h₁.1.symm.subset (f.symm ⟨y.1, h₂.1.subset y.2⟩).2⟩
  have hf'_inj : Function.Injective f' := by
    intro x₁ x₂ hx
    have hx1 : (f ⟨x₁.1, h₁.1.subset x₁.2⟩).1 = (f ⟨x₂.1, h₁.1.subset x₂.2⟩).1 :=
      congrArg (fun z : K₂'.polyhedron => z.1) hx
    have hx2 : f ⟨x₁.1, h₁.1.subset x₁.2⟩ = f ⟨x₂.1, h₁.1.subset x₂.2⟩ :=
      Subtype.ext hx1
    have hx3 : (⟨x₁.1, h₁.1.subset x₁.2⟩ : K₁.polyhedron) = ⟨x₂.1, h₁.1.subset x₂.2⟩ :=
      f.injective hx2
    exact Subtype.ext (congrArg (fun z : K₁.polyhedron => z.1) hx3)
  have hf'g' : ∀ y, f' (g' y) = y := by
    intro y
    apply Subtype.ext
    change (f (f.symm ⟨y.1, h₂.1.subset y.2⟩)).1 = y.1
    rw [f.apply_symm_apply]
  have hg'f' : ∀ x, g' (f' x) = x := by
    intro x
    apply Subtype.ext
    change (f.symm (f ⟨x.1, h₁.1.subset x.2⟩)).1 = x.1
    rw [f.symm_apply_apply]
  intro τ hτK
  let b : EuclideanSpace ℝ (Fin m) := τ.vertices.centroid ℝ id
  have hb_car : b ∈ τ.carrier := Finset.centroid_mem_convexHull τ.vertices τ.nonempty
  have hb_poly : b ∈ K₂'.polyhedron := Set.mem_biUnion hτK hb_car
  let x₀ : K₁'.polyhedron := g' ⟨b, hb_poly⟩
  have hx₀_eq : f' x₀ = ⟨b, hb_poly⟩ := hf'g' ⟨b, hb_poly⟩
  rcases Set.mem_iUnion₂.mp x₀.2 with ⟨σ, hσK, hx₀_σ⟩
  rcases hsimp σ hσK with ⟨τ₀, hτ₀K, A, hAv, hAf⟩
  have hA_inj : Set.InjOn A (σ.vertices : Set (EuclideanSpace ℝ (Fin n))) := by
    intro v₁ hv₁ v₂ hv₂ hAv_eq
    have hv₁_car : v₁ ∈ σ.carrier := subset_convexHull ℝ _ hv₁
    have hv₂_car : v₂ ∈ σ.carrier := subset_convexHull ℝ _ hv₂
    have hv₁_poly : v₁ ∈ K₁'.polyhedron := Set.mem_biUnion hσK hv₁_car
    have hv₂_poly : v₂ ∈ K₁'.polyhedron := Set.mem_biUnion hσK hv₂_car
    have h1 := hAf ⟨v₁, hv₁_poly⟩ hv₁_car
    have h2 := hAf ⟨v₂, hv₂_poly⟩ hv₂_car
    have hfeq : f' ⟨v₁, hv₁_poly⟩ = f' ⟨v₂, hv₂_poly⟩ := by
      apply Subtype.ext
      rw [h1, h2, hAv_eq]
    exact congrArg Subtype.val (hf'_inj hfeq)
  let σ_img : Simplex m :=
    { vertices := σ.vertices.image A
      nonempty := σ.nonempty.image A
      affineIndep := by
        let hincl : (σ.vertices.image A) ↪ τ₀.vertices :=
          ⟨fun w => ⟨w.1, by
            rcases Finset.mem_image.mp w.2 with ⟨v, hv, hAv_eq⟩
            rw [← hAv_eq]
            exact hAv v hv⟩, fun w₁ w₂ h => Subtype.ext (congrArg (fun z : τ₀.vertices => z.1) h)⟩
        exact τ₀.affineIndep.comp_embedding hincl }
  have hσ_img_face : σ_img.IsFace τ₀ := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    exact hAv v hv
  have hσ_imgK : σ_img ∈ K₂'.simplices := K₂'.face_closed hτ₀K hσ_img_face
  have hσ_img_car : σ_img.carrier = A '' σ.carrier := by
    unfold Simplex.carrier
    rw [Finset.coe_image, AffineMap.image_convexHull]
  have hb_img : b ∈ σ_img.carrier := by
    rw [hσ_img_car]
    refine ⟨x₀.1, hx₀_σ, ?_⟩
    rw [← hAf x₀ hx₀_σ]
    exact congrArg (fun z : K₂'.polyhedron => z.1) hx₀_eq
  obtain ⟨ρ, hρK, hρ_img, hρ_τ, hρ_car⟩ :=
    K₂'.inter_face hσ_imgK hτK ⟨b, hb_img, hb_car⟩
  have hb_ρ : b ∈ ρ.carrier := by
    rw [hρ_car]
    exact ⟨hb_img, hb_car⟩
  have hρ_eq_τ : ρ.vertices = τ.vertices := eq_of_centroid_mem_face τ ρ hρ_τ hb_ρ
  have hτ_sub_img : τ.vertices ⊆ σ.vertices.image A := by
    intro w hw
    rw [← hρ_eq_τ] at hw
    exact hρ_img hw
  let σ'_verts : Finset (EuclideanSpace ℝ (Fin n)) :=
    σ.vertices.filter (fun v => A v ∈ τ.vertices)
  have hσ'_ne : σ'_verts.Nonempty := by
    obtain ⟨w, hw⟩ := τ.nonempty
    rcases Finset.mem_image.mp (hτ_sub_img hw) with ⟨v, hv, rfl⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hw⟩⟩
  let σ' : Simplex n :=
    { vertices := σ'_verts
      nonempty := hσ'_ne
      affineIndep := by
        let hincl : σ'_verts ↪ σ.vertices :=
          ⟨fun v => ⟨v.1, (Finset.mem_filter.mp v.2).1⟩,
           fun v₁ v₂ h => Subtype.ext (congrArg (fun z : σ.vertices => z.1) h)⟩
        exact σ.affineIndep.comp_embedding hincl }
  have hσ'_face : σ'.IsFace σ := Finset.filter_subset _ _
  have hσ'K : σ' ∈ K₁'.simplices := K₁'.face_closed hσK hσ'_face
  have himg_σ' : σ'.vertices.image A = τ.vertices := by
    ext w
    simp only [σ', σ'_verts, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨_, hAv_τ⟩, rfl⟩
      exact hAv_τ
    · intro hw
      rcases Finset.mem_image.mp (hτ_sub_img hw) with ⟨v, hv, hAv_eq⟩
      exact ⟨v, ⟨hv, hAv_eq ▸ hw⟩, hAv_eq⟩
  have hinv_ex : ∀ w : τ.vertices, ∃ v : σ'.vertices, A v.1 = w.1 := by
    intro w
    have hw : w.1 ∈ σ'.vertices.image A := by
      rw [himg_σ']
      exact w.2
    rcases Finset.mem_image.mp hw with ⟨v, hv, hAv_eq⟩
    exact ⟨⟨v, hv⟩, hAv_eq⟩
  let invA : τ.vertices → σ'.vertices := fun w => Classical.choose (hinv_ex w)
  have hinvA_spec : ∀ w : τ.vertices, A (invA w).1 = w.1 := fun w =>
    Classical.choose_spec (hinv_ex w)
  have : Nonempty τ.vertices := τ.nonempty.to_subtype
  obtain ⟨B, hB⟩ := exists_affineMap_of_affineIndependent τ.affineIndep (fun w => (invA w).1)
  refine ⟨σ', hσ'K, B, ?_, ?_⟩
  · intro w hw
    rw [hB ⟨w, hw⟩]
    exact (invA ⟨w, hw⟩).2
  · intro y hy_car
    have hτ_car : τ.carrier = A '' σ'.carrier := by
      unfold Simplex.carrier
      rw [← himg_σ', Finset.coe_image, AffineMap.image_convexHull]
    have hy_img : y.1 ∈ A '' σ'.carrier := by
      rw [← hτ_car]
      exact hy_car
    rcases hy_img with ⟨x, hx_σ', hAx⟩
    have hx_σ : x ∈ σ.carrier := convexHull_mono hσ'_face hx_σ'
    have hx_poly : x ∈ K₁'.polyhedron := Set.mem_biUnion hσK hx_σ
    have hfx : f' ⟨x, hx_poly⟩ = y := by
      apply Subtype.ext
      rw [hAf ⟨x, hx_poly⟩ hx_σ, hAx]
    have hgx : (g' y : EuclideanSpace ℝ (Fin n)) = x := by
      have : g' y = ⟨x, hx_poly⟩ := by
        rw [← hfx, hg'f']
      exact congrArg Subtype.val this
    rw [hgx, ← hAx]
    have hBA_eq : Set.EqOn (B.comp A) (AffineMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        σ'.carrier := by
      have hverts : Set.EqOn (B.comp A) (AffineMap.id ℝ (EuclideanSpace ℝ (Fin n)))
          (σ'.vertices : Set (EuclideanSpace ℝ (Fin n))) := by
        intro v hv
        simp only [AffineMap.coe_comp, Function.comp_apply, AffineMap.id_apply]
        have hAv_τ : A v ∈ τ.vertices := (Finset.mem_filter.mp hv).2
        rw [hB ⟨A v, hAv_τ⟩]
        have hv_σ : v ∈ σ.vertices := hσ'_face hv
        have hinv_σ : (invA ⟨A v, hAv_τ⟩).1 ∈ σ.vertices :=
          hσ'_face (invA ⟨A v, hAv_τ⟩).2
        exact hA_inj hinv_σ hv_σ (hinvA_spec ⟨A v, hAv_τ⟩)
      intro z hz
      have hconv := (Finset.mem_convexHull' (R := ℝ) (s := σ'.vertices) (x := z)).mp hz
      rcases hconv with ⟨w, _, hw_sum, hw_pt⟩
      rw [← hw_pt]
      have h1 : (B.comp A) (∑ u ∈ σ'.vertices, w u • u) =
          ∑ u ∈ σ'.vertices, w u • (B.comp A) u := by
        have hdecomp : ∀ u : EuclideanSpace ℝ (Fin n),
            (B.comp A) u = (B.comp A).linear u + (B.comp A) 0 := fun u => by
          have h := (B.comp A).map_vadd 0 u
          simp only [vadd_eq_add, add_zero] at h
          exact h
        rw [hdecomp (∑ u ∈ σ'.vertices, w u • u), map_sum]
        have hsum_lin : ∑ u ∈ σ'.vertices, (B.comp A).linear (w u • u) =
            ∑ u ∈ σ'.vertices, w u • (B.comp A).linear u :=
          Finset.sum_congr rfl fun u _ => map_smul (B.comp A).linear (w u) u
        rw [hsum_lin]
        have hsum_aff : ∑ u ∈ σ'.vertices, w u • (B.comp A) u =
            (∑ u ∈ σ'.vertices, w u • (B.comp A).linear u) + (B.comp A) 0 := by
          have : ∑ u ∈ σ'.vertices, w u • (B.comp A) u =
              ∑ u ∈ σ'.vertices, (w u • (B.comp A).linear u + w u • (B.comp A) 0) :=
            Finset.sum_congr rfl fun u _ => by rw [hdecomp u, smul_add]
          rw [this, Finset.sum_add_distrib, ← Finset.sum_smul, hw_sum, one_smul]
        rw [hsum_aff]
      rw [h1]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu_eq := hverts hu
      simp only [AffineMap.id_apply] at hu_eq
      rw [hu_eq]
    exact (hBA_eq hx_σ').symm
