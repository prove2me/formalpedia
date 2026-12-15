-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P41.label_isometry
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:40:09.550527+00:00
-- url     : https://prove2.me/submissions/305305a1-168b-4f25-8340-d389a21f4291

import Definitions.hex_90.hex_e3.Def_QAlgorithms_Papers_Independent_Advance50_P41

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Advance50.P41

open Filter

open scoped Topology BigOperators Matrix ComplexConjugate

attribute [local instance] Classical.propDecidable Classical.decEq

namespace P41IsoHelpers
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def Qop (K : ι → Submodule ℂ E) (y0 y : ι) : E →L[ℂ] E :=
  if y = y0 then ContinuousLinearMap.id ℂ E - ∑ y' ∈ Finset.univ.erase y0, (K y').starProjection
  else (K y).starProjection

lemma proj_cross (K : ι → Submodule ℂ E) (hK : ∀ y y', y ≠ y' → K y ⟂ K y')
    (y y' : ι) (u v : E) :
    inner ℂ ((K y).starProjection u) ((K y').starProjection v) =
      if y = y' then inner ℂ u ((K y).starProjection v) else 0 := by
  split_ifs with h
  · subst h
    rw [Submodule.inner_starProjection_left_eq_right]
    rw [(Submodule.starProjection_eq_self_iff).2 (Submodule.starProjection_apply_mem _ _)]
  · exact (hK y y' h).inner_eq (Submodule.starProjection_apply_mem _ _)
      (Submodule.starProjection_apply_mem _ _)

lemma Qop_sum (K : ι → Submodule ℂ E) (hK : ∀ y y', y ≠ y' → K y ⟂ K y') (y0 : ι) (u v : E) :
    ∑ y, inner ℂ (Qop K y0 y u) (Qop K y0 y v) = inner ℂ u v := by
  set T := fun y => (K y).starProjection
  set F := Finset.univ.erase y0
  have hS1 : inner ℂ (∑ y ∈ F, T y u) (∑ y ∈ F, T y v) = ∑ y ∈ F, inner ℂ u (T y v) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [inner_sum]
    rw [Finset.sum_eq_single y]
    · simp [T, proj_cross K hK]
    · intro b _ hb; simp only [T]; rw [proj_cross K hK]; simp [Ne.symm hb]
    · intro h; exact absurd hy h
  have hS2 : inner ℂ (∑ y ∈ F, T y u) v = ∑ y ∈ F, inner ℂ u (T y v) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    exact Submodule.inner_starProjection_left_eq_right _ _ _
  have hS3 : inner ℂ u (∑ y ∈ F, T y v) = ∑ y ∈ F, inner ℂ u (T y v) := by
    rw [inner_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y0)]
  have h0 : Qop K y0 y0 = ContinuousLinearMap.id ℂ E - ∑ y' ∈ F, T y' := by
    simp [Qop, F, T]
  have h1 : ∀ y ∈ F, Qop K y0 y = T y := by
    intro y hy; simp [Qop, (Finset.mem_erase.1 hy).1, T]
  rw [Finset.sum_congr rfl (fun y hy => by rw [h1 y hy])]
  rw [h0]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_id', id,
    ContinuousLinearMap.sum_apply]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hS1, hS2, hS3]
  have : ∑ y ∈ F, inner ℂ (T y u) (T y v) = ∑ y ∈ F, inner ℂ u (T y v) := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [proj_cross K hK]; simp [T]
  rw [this]; ring

lemma Qop_mem (K : ι → Submodule ℂ E) (hK : ∀ y y', y ≠ y' → K y ⟂ K y') (y0 y y' : ι)
    (v : E) (hv : v ∈ K y) : Qop K y0 y' v = if y' = y then v else 0 := by
  have hT : ∀ z, (K z).starProjection v = if z = y then v else 0 := by
    intro z
    split_ifs with h
    · subst h; exact (Submodule.starProjection_eq_self_iff).2 hv
    · rw [Submodule.starProjection_apply_eq_zero_iff]
      exact (hK y z (Ne.symm h)).le hv
  by_cases h0 : y' = y0
  · subst h0
    simp only [Qop, if_true, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_id', id,
      ContinuousLinearMap.sum_apply, hT]
    by_cases hy : y = y'
    · subst hy; simp
    · rw [Finset.sum_ite_eq' (Finset.univ.erase y') y]
      simp [Ne.symm hy, hy]
  · simp only [Qop, h0, if_false]; exact hT y'

end P41IsoHelpers

namespace P41IsoHelpers2

lemma label_eq_iff {X A C : Type} [Fintype A] [Fintype C] (s : ProductPureSource X A C) (x z : X) :
    s.label x = s.label z ↔ Relation.EqvGen s.adjacent x z := by
  unfold ProductPureSource.label
  exact Quotient.eq (r := Relation.EqvGen.setoid s.adjacent)

lemma mat_apply {n : Type} [Fintype n] [DecidableEq n] (L : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
    (v : EuclideanSpace ℂ n) (r : n) :
    ∑ j, L (EuclideanSpace.single j 1) r * v j = L v r := by
  conv_rhs => rw [← (EuclideanSpace.basisFun n ℂ).sum_repr v]
  simp [map_sum, map_smul, mul_comm]

lemma inner_eq_sum {n : Type} [Fintype n] (u v : EuclideanSpace ℂ n) :
    inner ℂ u v = ∑ r, star (u r) * v r := by
  simp [PiLp.inner_apply, mul_comm]

lemma conj_pure {n k : Type} [Fintype n] [Fintype k] (M : Matrix k n ℂ) (ψ : EuclideanSpace ℂ n) :
    M * pureDensity ψ * Mᴴ = pureDensity (WithLp.toLp 2 (M.mulVec (WithLp.ofLp ψ))) := by
  ext a b
  simp only [pureDensity, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp [RCLike.star_def]
  ring

end P41IsoHelpers2

open P41IsoHelpers P41IsoHelpers2 in
theorem solution {X A C : Type} [Fintype A] [Fintype C] [Countable X]
    (s : ProductPureSource X A C) (hs : s.Valid) :
    ∃ m : ℕ, ∃ e : IrreducibleLabel s ≃ Fin (m + 1),
    ∃ V : Matrix ((A × C) × Fin (m + 1)) (A × C) ℂ,
    ∃ R : Superop ((A × C) × Fin (m + 1)) (A × C),
      Accepted.IsIso V ∧ IsChannel R ∧
      (∀ x, WithLp.toLp 2 (V.mulVec (WithLp.ofLp (s.joint x))) =
        tensorVec (s.joint x) (ket (e (s.label x)))) ∧
      (∀ x, R (conjSuperop V (pureDensity (s.joint x))) = pureDensity (s.joint x)) := by
  have hne0 : ∀ {n : Type} [Fintype n] (ψ : EuclideanSpace ℂ n), ‖ψ‖ = 1 → ∃ a, ψ a ≠ 0 := by
    intro n _ ψ h
    by_contra hc
    push_neg at hc
    have : ψ = 0 := by ext a; simp [hc a]
    rw [this, norm_zero] at h; exact zero_ne_one h
  have hjoint_ne : ∀ x, s.joint x ≠ 0 := by
    intro x h
    obtain ⟨a, ha⟩ := hne0 _ (hs.2.1 x)
    obtain ⟨c, hc⟩ := hne0 _ (hs.2.2 x)
    have := congrArg (fun v : EuclideanSpace ℂ (A × C) => v (a, c)) h
    simp [ProductPureSource.joint, tensorVec] at this
    tauto
  have hfin : Finite (IrreducibleLabel s) := by
    let f : IrreducibleLabel s → EuclideanSpace ℂ (A × C) := fun y => s.joint y.out
    have hli : LinearIndependent ℂ f := by
      refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun y => hjoint_ne _) ?_
      intro y y' hyy
      by_contra h
      apply hyy
      have : s.label y.out = s.label y'.out := (label_eq_iff s _ _).2 (Relation.EqvGen.rel _ _ h)
      exact (Quotient.out_eq y).symm.trans (this.trans (Quotient.out_eq y'))
    exact hli.finite
  letI : Fintype (IrreducibleLabel s) := Fintype.ofFinite _
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := s.law.total
    simp at this
  obtain ⟨x0⟩ := hX
  have hcard : 0 < Fintype.card (IrreducibleLabel s) := Fintype.card_pos_iff.2 ⟨s.label x0⟩
  let m := Fintype.card (IrreducibleLabel s) - 1
  let e : IrreducibleLabel s ≃ Fin (m + 1) :=
    (Fintype.equivFin _).trans (finCongr (by omega))
  let K : IrreducibleLabel s → Submodule ℂ (EuclideanSpace ℂ (A × C)) :=
    fun y => s.fiberSpan s.label y
  have hK : ∀ y y', y ≠ y' → K y ⟂ K y' := by
    intro y z hyz
    simp only [K, ProductPureSource.fiberSpan]
    rw [Submodule.isOrtho_span]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨w, hw, rfl⟩
    by_contra hne
    have : s.label x = s.label w := (label_eq_iff s x w).2 (Relation.EqvGen.rel _ _ hne)
    exact hyz (hx.symm.trans (this.trans hw))
  let Q := Qop K (s.label x0)
  have hQ : ∀ x y, Q y (s.joint x) = if y = s.label x then s.joint x else 0 :=
    fun x y => Qop_mem K hK _ (s.label x) y _ (Submodule.subset_span ⟨x, rfl, rfl⟩)
  let V : Matrix ((A × C) × Fin (m + 1)) (A × C) ℂ :=
    Matrix.of fun p j => Q (e.symm p.2) (EuclideanSpace.single j 1) p.1
  let Ek : Fin (m + 1) → Matrix (A × C) ((A × C) × Fin (m + 1)) ℂ :=
    fun k => Matrix.of fun r q => if q = (r, k) then 1 else 0
  have hVmul : ∀ x (p : (A × C) × Fin (m + 1)),
      V.mulVec (WithLp.ofLp (s.joint x)) p =
        if e.symm p.2 = s.label x then s.joint x p.1 else 0 := by
    intro x p
    simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply]
    rw [mat_apply, hQ]
    split_ifs <;> simp
  refine ⟨m, e, V, krausApply Ek, ?_, ⟨m + 1, Ek, ?_, fun ρ => rfl⟩, ?_, ?_⟩
  · -- isometry
    show Vᴴ * V = 1
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [Matrix.conjTranspose_apply, V, Matrix.of_apply]
    have : ∀ k : Fin (m + 1), ∑ r, star (Q (e.symm k) (EuclideanSpace.single i 1) r) *
        Q (e.symm k) (EuclideanSpace.single j 1) r =
        inner ℂ (Q (e.symm k) (EuclideanSpace.single i 1)) (Q (e.symm k) (EuclideanSpace.single j 1)) :=
      fun k => (inner_eq_sum _ _).symm
    rw [Finset.sum_congr rfl (fun k _ => this k)]
    rw [e.symm.sum_comp (fun y => inner ℂ (Q y (EuclideanSpace.single i 1)) (Q y (EuclideanSpace.single j 1)))]
    rw [Qop_sum K hK]
    simp [EuclideanSpace.inner_single_left, Matrix.one_apply, EuclideanSpace.single_apply, eq_comm]
  · -- Kraus normalization
    show ∑ k, (Ek k)ᴴ * Ek k = 1
    ext ⟨r, k⟩ ⟨r', k'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Ek, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, ite_and]
    simp [Finset.sum_ite_eq, eq_comm]
  · intro x
    ext p
    rw [PiLp.toLp_apply, hVmul]
    simp only [tensorVec, ket, EuclideanSpace.single_apply]
    by_cases h : p.2 = e (s.label x)
    · have : e.symm p.2 = s.label x := by rw [h]; simp
      simp [h, this]
    · have : e.symm p.2 ≠ s.label x := by
        intro h'; apply h; rw [← h']; simp
      simp [h, this]
  · intro x
    simp only [krausApply, conjSuperop]
    have hEV : ∀ k, Ek k * V = fun r j => V (r, k) j := by
      intro k; ext r j
      simp [Ek, Matrix.mul_apply, Matrix.of_apply]
    have hterm : ∀ k, Ek k * (V * pureDensity (s.joint x) * Vᴴ) * (Ek k)ᴴ =
        if k = e (s.label x) then pureDensity (s.joint x) else 0 := by
      intro k
      have : Ek k * (V * pureDensity (s.joint x) * Vᴴ) * (Ek k)ᴴ =
          (Ek k * V) * pureDensity (s.joint x) * (Ek k * V)ᴴ := by
        simp [Matrix.mul_assoc, Matrix.conjTranspose_mul]
      rw [this, conj_pure, hEV]
      have hv : WithLp.toLp 2 (Matrix.mulVec (fun r j => V (r, k) j) (WithLp.ofLp (s.joint x))) =
          if k = e (s.label x) then s.joint x else 0 := by
        ext r
        have := hVmul x (r, k)
        simp only [Matrix.mulVec, dotProduct] at this ⊢
        rw [this]
        by_cases h : k = e (s.label x)
        · have : e.symm k = s.label x := by rw [h]; simp
          simp [h, this]
        · have : e.symm k ≠ s.label x := by
            intro h'; apply h; rw [← h']; simp
          simp [h, this]
      rw [hv]
      split_ifs
      · rfl
      · ext a b; simp [pureDensity]
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    simp
