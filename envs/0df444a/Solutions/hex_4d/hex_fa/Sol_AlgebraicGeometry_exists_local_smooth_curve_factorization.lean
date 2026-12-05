-- Prove2me | solution 1 for AlgebraicGeometry.exists_local_smooth_curve_factorization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:43:53.473657+00:00
-- url     : https://prove2.me/submissions/e0afac9b-b591-48b3-8462-8efd5d01c36d

import Mathlib
import Definitions.hex_84.hex_7a.Def_AlgebraicGeometry_SmoothRelativeCurveFactorization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.exists_local_smooth_curve_factorization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

private lemma local_standard_etale_polynomial_chart
    {X S : Scheme.{u}} (f : X ⟶ S) (d : ℕ)
    [instSmooth : SmoothOfRelativeDimension (d + 2) f] (x : X) :
    ∃ (T : S.Opens) (_ : IsAffineOpen T) (U : X.Opens) (_ : IsAffineOpen U)
      (_ : x ∈ U) (e : U ≤ f ⁻¹ᵁ T)
      (g : MvPolynomial (Fin (d + 2)) Γ(S, T) →+* Γ(X, U)),
      g.comp MvPolynomial.C = (f.appLE T U e).hom ∧ g.Etale := by
  obtain ⟨T, hT, U, hU, hx, hsub, hstandard⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := d + 2) (f := f) x
  obtain ⟨g, hg, hetale⟩ :=
    RingHom.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial hstandard
  exact ⟨T, hT, U, hU, hx, hsub, g, hg, hetale⟩

private lemma local_etale_affine_space_chart
    {X S : Scheme.{u}} (f : X ⟶ S) (d : ℕ)
    [instSmooth : SmoothOfRelativeDimension (d + 2) f] (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U)
      (π : U.toScheme ⟶ 𝔸(ULift.{u} (Fin (d + 2)); S)),
      Etale π ∧
        π ≫ (𝔸(ULift.{u} (Fin (d + 2)); S) ↘ S) = U.ι ≫ f := by
  obtain ⟨T, hT, U, hU, hx, hsub, g, hg, het⟩ :=
    local_standard_etale_polynomial_chart f d x
  let E := MvPolynomial.renameEquiv Γ(S, T) (Equiv.ulift :
    ULift.{u} (Fin (d + 2)) ≃ Fin (d + 2))
  let gU : MvPolynomial (ULift.{u} (Fin (d + 2))) Γ(S, T) →+* Γ(X, U) :=
    g.comp E.toRingHom
  have hgU : gU.Etale :=
    RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective E.bijective) het
  have hgUC : gU.comp MvPolynomial.C = (f.appLE T U hsub).hom := by
    calc
      gU.comp MvPolynomial.C = g.comp MvPolynomial.C := by
        ext r
        exact congrArg g (E.commutes r)
      _ = _ := hg
  let π := hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom gU) ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin (d + 2))) Γ(S, T)).inv ≫
      AffineSpace.map (ULift.{u} (Fin (d + 2))) hT.fromSpec
  letI etSpec : Etale (Spec.map (CommRingCat.ofHom gU)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hgU
  letI openMap : IsOpenImmersion
      (AffineSpace.map (ULift.{u} (Fin (d + 2))) hT.fromSpec) :=
    MorphismProperty.of_isPullback
      (AffineSpace.isPullback_map hT.fromSpec).flip inferInstance
  refine ⟨U, hx, π, inferInstance, ?_⟩
  dsimp only [π]
  simp only [Category.assoc, AffineSpace.map_over,
    AffineSpace.SpecIso_inv_over_assoc]
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hgUC,
    CommRingCat.ofHom_hom, IsAffineOpen.SpecMap_appLE_fromSpec f hT hU hsub,
    IsAffineOpen.isoSpec_hom_fromSpec_assoc]

private lemma polynomial_standard_relative_dimension
    (R : Type u) [ringR : CommRing R] (k : ℕ) :
    Algebra.IsStandardSmoothOfRelativeDimension k R
      (MvPolynomial (ULift.{u} (Fin k)) R) := by
  classical
  let P : Algebra.SubmersivePresentation R
      (MvPolynomial (ULift.{u} (Fin k)) R) (ULift.{u} (Fin k)) Empty :=
    { toGenerators := Algebra.Generators.mvPolynomial R _
      relation := Empty.elim
      span_range_relation_eq_ker := by
        simp only [Set.range_eq_empty, Ideal.span_empty,
          Algebra.Generators.ker_mvPolynomial]
      map := Empty.elim
      map_inj := by intro i; exact Empty.elim i
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
        simp only [Matrix.det_isEmpty, map_one, isUnit_one] }
  exact P.isStandardSmoothOfRelativeDimension (by
    simp [Algebra.Presentation.dimension])

private lemma polynomial_spec_relative_dimension
    (R : Type u) [ringR : CommRing R] (k : ℕ) :
    SmoothOfRelativeDimension k
      (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : R →+* MvPolynomial (ULift.{u} (Fin k)) R))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension k)]
  apply RingHom.locally_of
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := k))
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap k).mpr
    (polynomial_standard_relative_dimension R k)

private lemma affine_space_relative_dimension (S : Scheme.{u}) (k : ℕ) :
    SmoothOfRelativeDimension k (𝔸(ULift.{u} (Fin k); S) ↘ S) := by
  letI stable : MorphismProperty.IsStableUnderBaseChange
      (@SmoothOfRelativeDimension k) :=
    smoothOfRelativeDimension_isStableUnderBaseChange k
  haveI smoothRespectsIsoK : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension k) := by
    first
      | exact (smoothOfRelativeDimension_isStableUnderBaseChange k).respectsIso
      | exact MorphismProperty.IsStableUnderBaseChange.respectsIso
  change SmoothOfRelativeDimension k (CategoryTheory.Limits.pullback.fst _ _)
  refine stable.of_isPullback (CategoryTheory.IsPullback.of_hasPullback _ _).flip ?_
  letI terminalIso : IsIso (CategoryTheory.Limits.terminal.from
      (Spec (.of (ULift.{u} ℤ)))) :=
    CategoryTheory.Limits.isIso_of_isTerminal specULiftZIsTerminal
      CategoryTheory.Limits.terminalIsTerminal _
  rw [← CategoryTheory.Limits.terminal.comp_from
      (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : ULift.{u} ℤ →+*
          MvPolynomial (ULift.{u} (Fin k)) (ULift.{u} ℤ)))),
    MorphismProperty.cancel_right_of_respectsIso (P := @SmoothOfRelativeDimension k)]
  exact polynomial_spec_relative_dimension (ULift.{u} ℤ) k

private def affineTowerForward (S : Scheme.{u}) (d : ℕ) :
    𝔸(ULift.{u} (Fin (d + 2)); S) ⟶
      𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin (d + 1)); S)) :=
  AffineSpace.homOfVector (affineCurveProjection S d)
    (fun _ => AffineSpace.coord S (ULift.up (0 : Fin (d + 2))))

private lemma affine_tower_forward_over (S : Scheme.{u}) (d : ℕ) :
    affineTowerForward S d ≫
      (𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin (d + 1)); S)) ↘
        𝔸(ULift.{u} (Fin (d + 1)); S)) = affineCurveProjection S d :=
  AffineSpace.homOfVector_over _ _

private def affineTowerBackward (S : Scheme.{u}) (d : ℕ) :
    𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin (d + 1)); S)) ⟶
      𝔸(ULift.{u} (Fin (d + 2)); S) :=
  AffineSpace.homOfVector
    ((𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin (d + 1)); S)) ↘
      𝔸(ULift.{u} (Fin (d + 1)); S)) ≫
        (𝔸(ULift.{u} (Fin (d + 1)); S) ↘ S))
    (fun i => Fin.cases
      (AffineSpace.coord 𝔸(ULift.{u} (Fin (d + 1)); S) (ULift.up (0 : Fin 1)))
      (fun j => (𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin (d + 1)); S)) ↘
        𝔸(ULift.{u} (Fin (d + 1)); S)).appTop
          (AffineSpace.coord S (ULift.up j))) i.down)

private lemma affine_tower_backward_over (S : Scheme.{u}) (d : ℕ) :
    affineTowerBackward S d ≫ (𝔸(ULift.{u} (Fin (d + 2)); S) ↘ S) =
      (𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin (d + 1)); S)) ↘
        𝔸(ULift.{u} (Fin (d + 1)); S)) ≫
          (𝔸(ULift.{u} (Fin (d + 1)); S) ↘ S) :=
  AffineSpace.homOfVector_over _ _

private lemma affine_tower_forward_coord (S : Scheme.{u}) (d : ℕ) :
    (affineTowerForward S d).appTop
      (AffineSpace.coord 𝔸(ULift.{u} (Fin (d + 1)); S) (ULift.up (0 : Fin 1))) =
        AffineSpace.coord S (ULift.up (0 : Fin (d + 2))) :=
  AffineSpace.homOfVector_appTop_coord _ _ _

private lemma affine_tower_backward_zero (S : Scheme.{u}) (d : ℕ) :
    (affineTowerBackward S d).appTop
      (AffineSpace.coord S (ULift.up (0 : Fin (d + 2)))) =
        AffineSpace.coord 𝔸(ULift.{u} (Fin (d + 1)); S) (ULift.up (0 : Fin 1)) := by
  simp [affineTowerBackward]

private lemma affine_tower_backward_succ (S : Scheme.{u}) (d : ℕ)
    (j : Fin (d + 1)) :
    (affineTowerBackward S d).appTop
      (AffineSpace.coord S (ULift.up j.succ)) =
        (𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin (d + 1)); S)) ↘
          𝔸(ULift.{u} (Fin (d + 1)); S)).appTop
            (AffineSpace.coord S (ULift.up j)) := by
  simp [affineTowerBackward]

private lemma affine_tower_backward_projection (S : Scheme.{u}) (d : ℕ) :
    affineTowerBackward S d ≫ affineCurveProjection S d =
      (𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin (d + 1)); S)) ↘
        𝔸(ULift.{u} (Fin (d + 1)); S)) := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc]
    change affineTowerBackward S d ≫
      (AffineSpace.reindex _ S ≫ _) = _
    rw [AffineSpace.reindex_over, affine_tower_backward_over]
  · rintro ⟨j⟩
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    change (affineTowerBackward S d).appTop
      ((AffineSpace.reindex _ S).appTop (AffineSpace.coord S (ULift.up j))) = _
    rw [AffineSpace.reindex_appTop_coord, affine_tower_backward_succ]

private def affineTowerIso (S : Scheme.{u}) (d : ℕ) :
    𝔸(ULift.{u} (Fin (d + 2)); S) ≅
      𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin (d + 1)); S)) where
  hom := affineTowerForward S d
  inv := affineTowerBackward S d
  hom_inv_id := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, affine_tower_backward_over,
        ← Category.assoc, affine_tower_forward_over, Category.id_comp]
      exact AffineSpace.reindex_over _ S
    · rintro ⟨i⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          affine_tower_backward_zero, affine_tower_forward_coord]
        rfl
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          affine_tower_backward_succ, ← CommRingCat.comp_apply,
          ← Scheme.Hom.comp_appTop, affine_tower_forward_over]
        exact AffineSpace.reindex_appTop_coord _ S (ULift.up j)
  inv_hom_id := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, affine_tower_forward_over,
        affine_tower_backward_projection, Category.id_comp]
    · intro i
      have hi : i = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        affine_tower_forward_coord, affine_tower_backward_zero]
      rfl

private lemma affine_curve_projection_relative_dimension (S : Scheme.{u}) (d : ℕ) :
    SmoothOfRelativeDimension 1 (affineCurveProjection S d) := by
  haveI smoothRespectsIso : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension 1) := by
    first
      | exact (smoothOfRelativeDimension_isStableUnderBaseChange 1).respectsIso
      | exact MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [← affine_tower_forward_over S d]
  exact (MorphismProperty.cancel_left_of_respectsIso
    (@SmoothOfRelativeDimension 1) (affineTowerIso S d).hom _).mpr
      (affine_space_relative_dimension 𝔸(ULift.{u} (Fin (d + 1)); S) 1)

/-- Locally, a smooth morphism of relative dimension $d+2$ factors as a smooth curve over $\mathbb A^{d+1}$ -/
theorem _root_.solution
    {X S : Scheme.{u}} (f : X ⟶ S) (d : ℕ)
    [instSmooth : SmoothOfRelativeDimension (d + 2) f] (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U)
      (π : U.toScheme ⟶ 𝔸(ULift.{u} (Fin (d + 2)); S)),
      Etale π ∧
      π ≫ (𝔸(ULift.{u} (Fin (d + 2)); S) ↘ S) = U.ι ≫ f ∧
      SmoothOfRelativeDimension 1 (π ≫ affineCurveProjection S d) ∧
      SmoothOfRelativeDimension (d + 1)
        (𝔸(ULift.{u} (Fin (d + 1)); S) ↘ S) ∧
      ∃ e : 𝔸(ULift.{u} (Fin (d + 2)); S) ≅
          𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin (d + 1)); S)),
        e.hom ≫ (𝔸(ULift.{u} (Fin 1);
          𝔸(ULift.{u} (Fin (d + 1)); S)) ↘ 𝔸(ULift.{u} (Fin (d + 1)); S)) =
            affineCurveProjection S d ∧ Etale (π ≫ e.hom) := by
  obtain ⟨U, hx, π, hEt, hπ⟩ := local_etale_affine_space_chart f d x
  letI etPi : Etale π := hEt
  letI curveProjection : SmoothOfRelativeDimension 1 (affineCurveProjection S d) :=
    affine_curve_projection_relative_dimension S d
  have hcurve : SmoothOfRelativeDimension 1 (π ≫ affineCurveProjection S d) := by
    simpa only [Nat.zero_add] using
      (smoothOfRelativeDimension_comp (n := 0) (m := 1) π (affineCurveProjection S d))
  refine ⟨U, hx, π, hEt, hπ, hcurve, affine_space_relative_dimension S (d + 1),
    affineTowerIso S d, affine_tower_forward_over S d, ?_⟩
  change Etale (π ≫ (affineTowerIso S d).hom)
  infer_instance

end AlgebraicGeometry
end

end
