-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.bijective_etale_cyclic_cohomology_prime_to_characteristic_on_finite_projectiveLine_cover
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @tomasz
-- created : 2026-11-28T11:10:23.704898+00:00
-- url     : https://prove2.me/submissions/5ed83b51-8546-4576-83b8-94683457d8e5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_01.hex_72.Def_AlgebraicGeometry_EtaleCohomologyRestriction
import Definitions.hex_0d.hex_f3.Def_AlgebraicGeometry_EtaleFiniteCurveModelComparison
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RegularLocalRing.Defs
import Theorems.hex_b0.hex_c3.Thm_AlgebraicGeometry_ProjSpace_isPullback_map
import Theorems.hex_4e.hex_47.Thm_AlgebraicGeometry_Scheme_bijective_etale_cyclic_cohomology_prime_to_characteristic_on_smooth_proper_curve
import Theorems.hex_51.hex_8a.Thm_AlgebraicGeometry_Smooth_isDomain_and_isIntegrallyClosed_stalk
import Theorems.hex_d0.hex_c6.Thm_AlgebraicGeometry_exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral
import Theorems.hex_79.hex_69.Thm_AlgebraicGeometry_smooth_of_regular_stalks_over_perfect_field

noncomputable section

section

attribute [local instance] etaleHasSheafify etaleHasExt etaleEnoughInjectives

section

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace PhilipponReducedClosedSubscheme

theorem isReduced_of_radical_eq {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : I.radical = I) : IsReduced I.subscheme := by
  have hU (U : X.affineOpens) : (I.ideal U).IsRadical := by
    apply Ideal.radical_eq_iff.mp
    exact congrArg (fun J : X.IdealSheafData => J.ideal U) h
  haveI (U : X.affineOpens) : _root_.IsReduced (Γ(X, U) ⧸ I.ideal U) :=
    (Ideal.isRadical_iff_quotient_reduced (I.ideal U)).mp (hU U)
  haveI (U : X.affineOpens) : IsReduced (I.subschemeCover.openCover.X U) := by
    change IsReduced (Spec (CommRingCat.of (Γ(X, U) ⧸ I.ideal U)))
    infer_instance
  exact IsReduced.of_openCover I.subscheme I.subschemeCover.openCover

end PhilipponReducedClosedSubscheme

end

section

set_option autoImplicit false
set_option maxHeartbeats 360000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.IdealSheafData


namespace PhilipponEtaleIntegralReduction

universe u

variable {X : Scheme.{u}}

private def piece (S : Closeds X) : Scheme.{u} := (vanishingIdeal S).subscheme

private def ι (S : Closeds X) : piece S ⟶ X := (vanishingIdeal S).subschemeι

private instance closed_ι (S : Closeds X) : IsClosedImmersion (ι S) := by
  change IsClosedImmersion (vanishingIdeal S).subschemeι
  infer_instance

private theorem range_ι (S : Closeds X) : Set.range (ι S) = (S : Set X) := by
  change Set.range (vanishingIdeal S).subschemeι = (S : Set X)
  rw [range_subschemeι, coe_support_vanishingIdeal]

private instance reduced_piece (S : Closeds X) : AlgebraicGeometry.IsReduced (piece S) :=
  PhilipponReducedClosedSubscheme.isReduced_of_radical_eq _ (vanishingIdeal_support.symm)

private theorem integral_piece (S : Closeds X) (hS : IsIrreducible (S : Set X)) :
    IsIntegral (piece S) := by
  have h : IrreducibleSpace (Set.range (ι S)) := isIrreducible_iff_irreducibleSpace.mp
    ((range_ι S).symm ▸ hS)
  have : IrreducibleSpace (piece S) :=
    (ι S).isClosedEmbedding.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr h
  exact isIntegral_of_irreducibleSpace_of_isReduced (piece S)

private def incl {S C : Closeds X} (h : S ≤ C) : piece S ⟶ piece C :=
  inclusion (vanishingIdeal_antimono h)

private theorem incl_ι {S C : Closeds X} (h : S ≤ C) : incl h ≫ ι C = ι S :=
  inclusion_subschemeι _

private instance incl_closed {S C : Closeds X} (h : S ≤ C) : IsClosedImmersion (incl h) := by
  have : IsClosedImmersion (incl h ≫ ι C) := by
    rw [incl_ι h]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion (incl h) (ι C)

private theorem closed_cover {S T C : Closeds X} (hs : S ≤ C) (ht : T ≤ C) (h : S ⊔ T = C) :
    Set.range (incl hs) ∪ Set.range (incl ht) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x => ?_
  have hx : ι C x ∈ (C : Set X) := (range_ι C) ▸ Set.mem_range_self x
  have h' : (S : Set X) ∪ (T : Set X) = (C : Set X) :=
    congrArg (fun B : Closeds X => (B : Set X)) h
  have hx' : ι C x ∈ (S : Set X) ∪ (T : Set X) := h'.symm ▸ hx
  rcases hx' with hx | hx
  · obtain ⟨y, hy⟩ := (range_ι S).symm ▸ hx
    refine Or.inl ⟨y, (ι C).isClosedEmbedding.injective ?_⟩
    rwa [← Scheme.Hom.comp_apply, incl_ι]
  · obtain ⟨y, hy⟩ := (range_ι T).symm ▸ hx
    refine Or.inr ⟨y, (ι C).isClosedEmbedding.injective ?_⟩
    rwa [← Scheme.Hom.comp_apply, incl_ι]

section Intersection

variable {S T C : Closeds X} (hs : S ≤ C) (ht : T ≤ C)

private abbrev intersection := pullback (incl hs) (incl ht)

private abbrev intersectionι : intersection hs ht ⟶ piece C :=
  pullback.fst (incl hs) (incl ht) ≫ incl hs

private def intersectionReduction : piece (S ⊓ T) ⟶ intersection hs ht :=
  pullback.lift (incl inf_le_left) (incl inf_le_right) (by
    apply (cancel_mono (ι C)).mp
    simp only [Category.assoc, incl_ι])

private theorem intersectionReduction_comp :
    intersectionReduction hs ht ≫ intersectionι hs ht ≫ ι C = ι (S ⊓ T) := by
  rw [← Category.assoc, ← Category.assoc, intersectionReduction, pullback.lift_fst,
    Category.assoc, incl_ι, incl_ι]

private instance : IsClosedImmersion (intersectionReduction hs ht) := by
  have : IsClosedImmersion (intersectionReduction hs ht ≫ (intersectionι hs ht ≫ ι C)) := by
    rw [intersectionReduction_comp hs ht]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion (intersectionReduction hs ht)
    (intersectionι hs ht ≫ ι C)

private instance : Surjective (intersectionReduction hs ht) where
  surj p := by
    let f := intersectionι hs ht ≫ ι C
    have : IsClosedImmersion f := inferInstanceAs (IsClosedImmersion (intersectionι hs ht ≫ ι C))
    have hpS : f p ∈ (S : Set X) := by
      change ((pullback.fst (incl hs) (incl ht) ≫ incl hs) ≫ ι C) p ∈ _
      rw [Category.assoc]
      rw [incl_ι, Scheme.Hom.comp_apply, ← range_ι S]
      exact Set.mem_range_self _
    have hpT : f p ∈ (T : Set X) := by
      change ((pullback.fst (incl hs) (incl ht) ≫ incl hs) ≫ ι C) p ∈ _
      rw [pullback.condition, Category.assoc, incl_ι, Scheme.Hom.comp_apply,
        ← range_ι T]
      exact Set.mem_range_self _
    obtain ⟨z, hz⟩ := (range_ι (S ⊓ T)).symm ▸ (show f p ∈ ((S ⊓ T : Closeds X) : Set X) from ⟨hpS, hpT⟩)
    refine ⟨z, f.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, show intersectionReduction hs ht ≫ f = ι (S ⊓ T) from
      intersectionReduction_comp hs ht, hz]

end Intersection

private theorem split_closed {C : Closeds X} (hne : (C : Set X).Nonempty)
    (hC : ¬ IsIrreducible (C : Set X)) :
    ∃ S T : Closeds X, S < C ∧ T < C ∧ S ⊔ T = C := by
  have h : ¬ IsPreirreducible (C : Set X) := fun hp => hC ⟨hne, hp⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed] at h
  simp only [not_forall, not_or] at h
  obtain ⟨S, T, hS, hT, hcover, hnS, hnT⟩ := h
  let s : Closeds X := ⟨S, hS⟩
  let t : Closeds X := ⟨T, hT⟩
  refine ⟨C ⊓ s, C ⊓ t, lt_of_le_of_ne inf_le_left ?_, lt_of_le_of_ne inf_le_left ?_, ?_⟩
  · intro he
    exact hnS (he ▸ inf_le_right : C ≤ s)
  · intro he
    exact hnT (he ▸ inf_le_right : C ≤ t)
  · rw [← inf_sup_left]
    exact inf_eq_left.mpr hcover

private theorem complement_piece (C : Closeds X) (U : (piece C).Opens) (hU : Nonempty U) :
    ∃ (S : Closeds X) (h : S < C), Set.range (incl h.le) = (U : Set (piece C))ᶜ := by
  let S : Closeds X := ⟨ι C '' (U : Set (piece C))ᶜ,
    (ι C).isClosedEmbedding.isClosedMap _ U.isOpen.isClosed_compl⟩
  have hle : S ≤ C := by
    rintro _ ⟨y, _, rfl⟩
    change (ι C) y ∈ (C : Set X)
    exact (range_ι C) ▸ Set.mem_range_self y
  have hproper : S < C := by
    refine lt_of_le_of_ne hle ?_
    intro he
    obtain ⟨x⟩ := hU
    have hxC : ι C x.val ∈ (C : Set X) := (range_ι C) ▸ Set.mem_range_self x.val
    have hxS : ι C x.val ∈ (S : Set X) := he.symm ▸ hxC
    obtain ⟨y, hy, hyx⟩ := hxS
    exact hy ((ι C).isClosedEmbedding.injective hyx ▸ x.property)
  refine ⟨S, hproper, ?_⟩
  ext x
  have hc : ι C x ∈ (S : Set X) ↔ x ∉ (U : Set (piece C)) := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact (ι C).isClosedEmbedding.injective hyx ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [Set.mem_compl_iff, ← hc, ← range_ι S]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, congrArg (fun f : piece S ⟶ X => f y) (incl_ι hproper.le).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, (ι C).isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, incl_ι, hy]

/-- Reduce a property of a proper scheme to its integral closed pieces. -/
theorem closed_induction (K : Type u) [Field K] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of K)) [IsProper π] (P : Scheme.{u} → Prop)
    (hintegral : ∀ {Y : Scheme.{u}} [IsIntegral Y] (σ : Y ⟶ Spec (.of K)) [IsProper σ],
      (∀ (U : Y.Opens), Nonempty U → ∃ (Z : Scheme.{u}) (i : Z ⟶ Y),
        IsClosedImmersion i ∧ Set.range i = (U : Set Y)ᶜ ∧ P Z) → P Y)
    (hempty : ∀ {Y : Scheme.{u}} [IsEmpty Y], P Y)
    (hthicken : ∀ {Y Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] [Surjective i],
      P Z → P Y)
    (hcover : ∀ {W Y Z : Scheme.{u}} (σ : W ⟶ Spec (.of K)) [IsProper σ]
      (i : Y ⟶ W) (j : Z ⟶ W) [IsClosedImmersion i] [IsClosedImmersion j],
      Set.range i ∪ Set.range j = Set.univ → P Y → P Z → P (pullback i j) → P W) : P X := by
  have : IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian π
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace π }
  have step : ∀ C : Closeds X, P (piece C) := by
    intro C
    refine wellFounded_lt.induction (C := fun C => P (piece C)) C ?_
    intro C ih
    let τ := ι C ≫ π
    have : IsProper τ := inferInstanceAs (IsProper (ι C ≫ π))
    by_cases hC : IsIrreducible (C : Set X)
    · have : IsIntegral (piece C) := integral_piece C hC
      refine hintegral τ fun U hU => ?_
      obtain ⟨S, hS, h⟩ := complement_piece C U hU
      exact ⟨piece S, incl hS.le, inferInstance, h, ih S hS⟩
    by_cases hne : (C : Set X).Nonempty
    · obtain ⟨S, T, hs, ht, hST⟩ := split_closed hne hC
      have hsT : S ⊓ T < C := lt_of_le_of_lt inf_le_left hs
      exact hcover τ (incl hs.le) (incl ht.le) (closed_cover hs.le ht.le hST)
        (ih _ hs) (ih _ ht) (hthicken (intersectionReduction hs.le ht.le) (ih _ hsT))
    · have : IsEmpty (piece C) := ⟨fun x => hne ⟨ι C x, (range_ι C) ▸ Set.mem_range_self x⟩⟩
      exact hempty
  have : Surjective (ι (⊤ : Closeds X)) := ⟨Set.range_eq_univ.mp (range_ι ⊤)⟩
  exact hthicken (ι (⊤ : Closeds X)) (step ⊤)

end PhilipponEtaleIntegralReduction

end

section

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits


namespace PhilipponEtaleProjectiveLineModels

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev Ab (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}
private abbrev Line (R : Type u) [CommRing R] := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R)

/-- Pulling back a projective line over an affine base gives the usual
projective line over the new affine base. -/
lemma exists_standardLine_model (R A : Type u) [CommRing R] [CommRing A]
    (v : Spec (.of A) ⟶ Spec (.of R)) :
    ∃ m : Line A ⟶ Line R, IsPullback (ProjSpace.π A 1) m v (ProjSpace.π R 1) := by
  let ρ := (Spec.preimage v).hom
  let : Algebra R A := ρ.toAlgebra
  let m := ProjSpace.map R A 1
  have hv : Spec.map (CommRingCat.ofHom (algebraMap R A)) = v := Spec.map_preimage v
  refine ⟨m, ?_⟩
  rw [← hv]
  exact (ProjSpace.isPullback_map R A 1).flip


end PhilipponEtaleProjectiveLineModels

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace PhilipponProjectiveNormalization

lemma topological_dimension_eq_iSup_stalk (X : Scheme.{u}) :
    topologicalKrullDim X = ⨆ x : X, ringKrullDim (X.presheaf.stalk x) := by
  rw [show topologicalKrullDim X = Order.krullDim X from
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  simp_rw [Order.krullDim_eq_iSup_coheight, ringKrullDim_stalk_eq_coheight]


end PhilipponProjectiveNormalization

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace PhilipponProjectiveLineCharts
variable (R : Type u) [CommRing R] (i : Fin 2)

abbrev grading := MvPolynomial.homogeneousSubmodule (Fin 2) R
abbrev chartRing := Away (grading R) (MvPolynomial.X i)

noncomputable def specialize :
    MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 1) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = i then 1 else MvPolynomial.X (0 : Fin 1))

lemma specialize_X_self : specialize R i (MvPolynomial.X i) = 1 := by
  simp [specialize]

lemma specialize_unit : IsUnit (specialize R i (MvPolynomial.X i)) :=
  isUnit_iff_exists_inv.mpr ⟨1, by rw [specialize_X_self]; simp⟩

noncomputable def fromAway : chartRing R i →+* MvPolynomial (Fin 1) R :=
  (Localization.awayLift (specialize R i) (MvPolynomial.X i)
    (specialize_unit R i)).comp
    (algebraMap (chartRing R i) (Localization.Away (MvPolynomial.X i :
      MvPolynomial (Fin 2) R)))

lemma fromAway_coeff (r : R) :
    fromAway R i (algebraMap R (chartRing R i) r) = MvPolynomial.C r := by
  change Localization.awayLift (specialize R i) _ (specialize_unit R i)
    ((algebraMap R (chartRing R i) r).val) = _
  rw [ProjSpace.val_algebraMap]
  simp only [Localization.awayLift, IsLocalization.Away.lift_eq]
  simp [specialize]

lemma fromAway_ratio (j : Fin 2) :
    fromAway R i (ProjSpace.ratio R 1 i j) = specialize R i (MvPolynomial.X j) := by
  change Localization.awayLift (specialize R i) _ (specialize_unit R i) (ProjSpace.ratio R 1 i j).val = _
  rw [ProjSpace.ratio, Away.val_mk]
  simpa only [one_pow, mul_one] using
    Localization.awayLift_mk (specialize R i) (MvPolynomial.X i)
      (MvPolynomial.X j) 1 (by rw [specialize_X_self]; simp) 1

noncomputable def fromAwayAlg : chartRing R i →ₐ[R] MvPolynomial (Fin 1) R where
  __ := fromAway R i
  commutes' := fromAway_coeff R i

lemma fromAwayAlg_apply (x : chartRing R i) : fromAwayAlg R i x = fromAway R i x := rfl

noncomputable def toAwayAlg : MvPolynomial (Fin 1) R →ₐ[R] chartRing R i :=
  MvPolynomial.aeval (fun _ : Fin 1 => ProjSpace.ratio R 1 i i.rev)

lemma toAwayAlg_X (j : Fin 1) : toAwayAlg R i (MvPolynomial.X j) = ProjSpace.ratio R 1 i i.rev :=
  MvPolynomial.aeval_X _ _

lemma from_to : (fromAwayAlg R i).comp (toAwayAlg R i) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, toAwayAlg_X, fromAwayAlg_apply, fromAway_ratio, AlgHom.id_apply]
  fin_cases i <;> fin_cases j <;> simp [specialize]

lemma to_from : (toAwayAlg R i).comp (fromAwayAlg R i) = AlgHom.id R _ := by
  apply AlgHom.ext_of_adjoin_eq_top (ProjSpace.adjoin_range_ratio R 1 i)
  rintro _ ⟨j, rfl⟩
  change toAwayAlg R i (fromAway R i (ProjSpace.ratio R 1 i j)) = ProjSpace.ratio R 1 i j
  rw [fromAway_ratio]
  fin_cases i <;> fin_cases j <;>
    simp [specialize, toAwayAlg, ProjSpace.ratio_self]

noncomputable def equiv : chartRing R i ≃ₐ[R] MvPolynomial (Fin 1) R :=
  AlgEquiv.ofAlgHom (fromAwayAlg R i) (toAwayAlg R i) (from_to R i) (to_from R i)

/-- The standard affine-space chart in projective space. -/
noncomputable def embedding : Spec (.of (MvPolynomial (Fin 1) R)) ⟶ Proj (grading R) :=
  Spec.map (CommRingCat.ofHom (equiv R i).toRingEquiv.toRingHom) ≫
    Proj.awayι (grading R) (MvPolynomial.X i)
      (ProjSpace.X_mem_one R 1 i) one_pos

instance embedding_isOpenImmersion : IsOpenImmersion (embedding R i) := by
  haveI : IsIso (CommRingCat.ofHom (equiv R i).toRingEquiv.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (equiv R i).bijective
  unfold embedding
  infer_instance

lemma embedding_over : embedding R i ≫ ProjSpace.π R 1 =
    Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 1) R)) := by
  rw [embedding, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (equiv R i).commutes r

end PhilipponProjectiveLineCharts

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order
open PhilipponProjectiveNormalization (topological_dimension_eq_iSup_stalk)

namespace PhilipponFiniteProjectiveLineDimension

universe u

private theorem affine_dimension_le {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (p : Y ⟶ X) [IsFinite p] : topologicalKrullDim Y ≤ topologicalKrullDim X := by
  let R := Γ(X, ⊤)
  let S := Γ(Y, ⊤)
  let : Algebra R S := p.appTop.hom.toAlgebra
  let : Module.Finite R S := RingHom.finite_algebraMap.mp p.finite_appTop
  let : Algebra.IsIntegral R S := inferInstance
  have h : ringKrullDim S ≤ ringKrullDim R := by
    refine krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
    intro a b hab
    let := a.isPrime
    exact Ideal.IsIntegral.comap_lt_comap (show a.asIdeal < b.asIdeal from hab)
  rw [IsHomeomorph.topologicalKrullDim_eq _ Y.isoSpec.hom.homeomorph.isHomeomorph,
    IsHomeomorph.topologicalKrullDim_eq _ X.isoSpec.hom.homeomorph.isHomeomorph]
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim S).trans_le
    (h.trans_eq (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).symm)

/-- A finite morphism does not increase Krull dimension. -/
theorem dimension_le_of_finite {X Y : Scheme.{u}} (p : Y ⟶ X) [IsFinite p] :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  rw [topological_dimension_eq_iSup_stalk Y]
  apply iSup_le
  intro y
  let i := X.affineCover.idx (p y)
  let U := (X.affineCover.f i).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange (X.affineCover.f i)
  let V := p ⁻¹ᵁ U
  let y' : V.toScheme := ⟨y, X.affineCover.covers (p y)⟩
  let : IsAffine (U : Scheme.{u}) := hU
  let : IsAffine (V : Scheme.{u}) := hU.preimage p
  have hc : coheight y = coheight y' := coheight_eq_of_isOpenImmersion (x := y') V.ι
  have hy : ringKrullDim (V.toScheme.presheaf.stalk y') ≤ topologicalKrullDim V := by
    rw [topological_dimension_eq_iSup_stalk]
    exact le_iSup (fun z => ringKrullDim (V.toScheme.presheaf.stalk z)) y'
  rw [ringKrullDim_stalk_eq_coheight] at hy
  rw [ringKrullDim_stalk_eq_coheight, hc]
  exact hy.trans ((affine_dimension_le (p ∣_ U)).trans (topologicalKrullDim_subspace_le X U))

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem standardLine_dimension_le (K : Type u) [Field K] :
    topologicalKrullDim (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)) ≤ 1 := by
  have hAffine : topologicalKrullDim (Spec (.of (MvPolynomial (Fin 1) K))) ≤ 1 := by
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin 1) K)) ≤ 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  rw [topological_dimension_eq_iSup_stalk]
  apply iSup_le
  intro x
  let D := ProjSpace.affineOpenCover K 1
  let C := D.openCover
  obtain ⟨i, z, rfl⟩ := C.exists_eq x
  let e := (PhilipponProjectiveLineCharts.equiv K i).toRingEquiv
  let ρ := CommRingCat.ofHom e.toRingHom
  let : IsIso ρ := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  let g : Spec (.of (MvPolynomial (Fin 1) K)) ⟶ C.X i := Spec.map ρ
  let : IsIso g := inferInstanceAs (IsIso (Spec.map ρ))
  have hC : topologicalKrullDim (C.X i) ≤ 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ g.homeomorph.isHomeomorph).symm.trans_le hAffine
  have hz : ringKrullDim ((C.X i).presheaf.stalk z) ≤ topologicalKrullDim (C.X i) := by
    rw [topological_dimension_eq_iSup_stalk]
    exact le_iSup (fun w => ringKrullDim ((C.X i).presheaf.stalk w)) z
  rw [ringKrullDim_stalk_eq_coheight] at hz
  rw [ringKrullDim_stalk_eq_coheight, coheight_eq_of_isOpenImmersion (C.f i)]
  exact hz.trans hC

/-- Finite covers of a projective line over a field have dimension at most one. -/
theorem dimension_le_one_of_finite_projectiveLine_cover {R K : Type u} [CommRing R] [Field K]
    (v : Spec (.of K) ⟶ Spec (.of R)) {P Y : Scheme.{u}}
    (r : P ⟶ Spec (.of K)) (d : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R))
    (h : IsPullback r d v (ProjSpace.π R 1)) (p : Y ⟶ P) [IsFinite p] :
    topologicalKrullDim Y ≤ 1 := by
  obtain ⟨m, hm⟩ := PhilipponEtaleProjectiveLineModels.exists_standardLine_model R K v
  let e := h.isoPullback ≪≫ hm.isoPullback.symm
  have hP := (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans_le
    (standardLine_dimension_le K)
  exact (dimension_le_of_finite p).trans hP

end PhilipponFiniteProjectiveLineDimension

end

section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace PhilipponRegularProjectiveCurveAlteration

-- These two proofs reuse PhilipponCurveAlteration's local argument,
-- without importing its algebraically closed smooth-cover theorem.
lemma regularLocalRing_of_integrallyClosed_of_dimension_le_one
    (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsDomain R] [IsIntegrallyClosed R] (hdim : ringKrullDim R ≤ 1) :
    IsRegularLocalRing R := by
  letI : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim
  have hprime : ∀ P : Ideal R, P ≠ ⊥ → P.IsPrime → P = IsLocalRing.maximalIdeal R := by
    intro P hP hp
    exact IsLocalRing.eq_maximalIdeal (hp.isMaximal_of_ne_bot hP)
  have hT : IsPrincipalIdealRing R ↔
      (IsIntegrallyClosed R ∧ ∀ P : Ideal R, P ≠ ⊥ → P.IsPrime → P = IsLocalRing.maximalIdeal R) :=
    (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 0 3
  letI : IsPrincipalIdealRing R := hT.mpr ⟨inferInstance, hprime⟩
  infer_instance

lemma stalk_dimension_le_topological {X : Scheme.{u}} (x : X) :
    ringKrullDim (X.presheaf.stalk x) ≤ topologicalKrullDim X := by
  rw [ringKrullDim_stalk_eq_coheight]
  exact (Order.coheight_le_krullDim x).trans_eq
    (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).symm


end PhilipponRegularProjectiveCurveAlteration

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PhilipponEtalePrimeTorsionComparison (restrict bijective_restrict_zero)
open PhilipponEtaleSmallSite (pullbackSheaves)


namespace PhilipponEtaleCurveComparisonReduction

universe u

private abbrev constant (X : Scheme.{u}) (A : Type u) [AddCommGroup A] :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of A)

variable {K E : Type u} [Field K] [Field E]
  (φ : K →+* E) (A : Type u) [AddCommGroup A]

private abbrev Comparison (X : Scheme.{u}) : Prop :=
  ∀ (r : X ⟶ Spec (.of K)) [IsProper r], topologicalKrullDim X ≤ 1 →
    ∀ {T : Scheme.{u}} (s : T ⟶ Spec (.of E)) (a : T ⟶ X),
      IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r →
      ∀ q : ℕ, Function.Bijective (restrict a (constant X A) q)

private theorem comparison_of_empty (X : Scheme.{u}) [IsEmpty X] : Comparison φ A X := by
  have subsingletonH {Y : Scheme.{u}} [IsEmpty Y] (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
      (q : ℕ) : Subsingleton (F.H q) := by
    apply Sheaf.subsingleton_H_of_isZero _ q
    rw [IsZero.iff_id_eq_zero]
    apply Sheaf.hom_ext
    ext W x
    have hW : IsEmpty W.unop.left := ⟨fun w => ‹IsEmpty Y›.false (W.unop.hom w)⟩
    exact (Scheme.subsingleton_sections_of_isEmpty hW F).elim _ _
  intro r _ hd T s a ha q
  let : IsEmpty T := ⟨fun t => ‹IsEmpty X›.false (a t)⟩
  let : Subsingleton ((constant X A).H q) := subsingletonH _ _
  let : Subsingleton (((pullbackSheaves a).obj (constant X A)).H q) := subsingletonH _ _
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ x⟩⟩

private theorem compare_closed_piece {X T Y : Scheme.{u}} (r : X ⟶ Spec (.of K))
    [IsProper r] (s : T ⟶ Spec (.of E)) (a : T ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r)
    (hdim : topologicalKrullDim X ≤ 1) (i : Y ⟶ X) [IsClosedImmersion i]
    (hY : Comparison φ A Y) :
    ∀ q, Function.Bijective (restrict (pullback.snd a i) (constant Y A) q) :=
  hY (i ≫ r) (i.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hdim)
    (pullback.fst a i ≫ s) (pullback.snd a i)
    ((IsPullback.of_hasPullback a i).flip.paste_vert h.flip).flip

private theorem comparison_of_integral_pieces {X : Scheme.{u}} (r : X ⟶ Spec (.of K))
    [IsProper r] (compare : ∀ (Y : Scheme.{u}) [IsIntegral Y], Comparison φ A Y) :
    Comparison φ A X := by
  refine PhilipponEtaleIntegralReduction.closed_induction K r (Comparison φ A) ?_
    (fun {Y} _ => comparison_of_empty φ A Y) ?_ ?_
  · intro Y _ f _ _
    exact compare Y
  · intro Y Z i _ _ hZ f _ hdim T s a h q
    exact (PhilipponEtaleFiniteModelFieldComparison.bijective_restrict_constant_iff_of_surjective_closedImmersion
      a i (AddCommGrpCat.of A) q).mpr (compare_closed_piece φ A f s a h hdim i hZ q)
  · intro W Y Z f _ i j _ _ hCover hY hZ hI g _ hdim T s a h q
    exact PhilipponEtaleClosedCoverComparison.bijective_restrict_of_closed_cover a i j hCover A
      (compare_closed_piece φ A g s a h hdim i hY)
      (compare_closed_piece φ A g s a h hdim j hZ)
      (compare_closed_piece φ A g s a h hdim (pullback.fst i j ≫ i) hI) q

variable [IsAlgClosed K] [IsAlgClosed E]

/-- Comparison on smooth integral proper curves implies comparison on all
proper schemes of dimension at most one. -/
theorem bijective_restrict_of_smooth_curves {X T : Scheme.{u}}
    (r : X ⟶ Spec (.of K)) [IsProper r] (hdim : topologicalKrullDim X ≤ 1)
    (s : T ⟶ Spec (.of E)) (a : T ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r)
    (compareSmooth : ∀ {Y V : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ Spec (.of K))
      [IsProper f] [Smooth f], topologicalKrullDim Y ≤ 1 →
      ∀ (g : V ⟶ Spec (.of E)) (b : V ⟶ Y),
        IsPullback g b (Spec.map (CommRingCat.ofHom φ)) f →
        ∀ q : ℕ, Function.Bijective (restrict b (constant Y A) (q + 1)))
    (q : ℕ) : Function.Bijective (restrict a (constant X A) q) := by
  have all : Comparison φ A X := comparison_of_integral_pieces φ A r (by
    intro Y _ f _ hdimY V g b hf n
    cases n with
    | zero =>
      exact bijective_restrict_zero b _ (AlgebraicGeometry.Scheme.isIso_etale_restrictGlobalSections_of_separably_closed_field_extension K E
        φ f g b hf _)
    | succ n =>
      obtain ⟨Z, p, hZ, hnormal, hp, _, _, hIso⟩ :=
        exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral K f
      let : IsIntegral Z := hZ
      let : IsFinite p := hp
      let f' := p ≫ f
      let : IsProper f' := inferInstanceAs (IsProper (p ≫ f))
      let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (p ≫ f)
      have hdimZ := (PhilipponFiniteProjectiveLineDimension.dimension_le_of_finite p).trans hdimY
      let : Smooth f' := smooth_of_regular_stalks_over_perfect_field K f' (by
        intro z
        let : IsIntegrallyClosed (Z.presheaf.stalk z) := hnormal z
        exact PhilipponRegularProjectiveCurveAlteration.regularLocalRing_of_integrallyClosed_of_dimension_le_one
          _ ((PhilipponRegularProjectiveCurveAlteration.stalk_dimension_le_topological z).trans hdimZ))
      let U := f.smoothLocus
      have hne : Nonempty U := ⟨⟨genericPoint Y, f.genericPoint_mem_smoothLocus_of_perfectField⟩⟩
      let : Smooth (U.ι ≫ f) := by
        apply Scheme.Hom.smoothLocus_eq_top_iff.mp
        rw [← Scheme.Hom.preimage_smoothLocus_eq]
        exact U.ι_preimage_self
      let : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
        IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
      let : IsIso (p ∣_ U) := hIso U (by
        intro y hy
        let x : U.toScheme := ⟨y, hy⟩
        let : IsIntegrallyClosed (U.toScheme.presheaf.stalk x) :=
          (Smooth.isDomain_and_isIntegrallyClosed_stalk (U.ι ≫ f) x).2
        exact IsIntegrallyClosed.of_equiv (asIso (U.ι.stalkMap x)).symm.commRingCatIsoToRingEquiv)
      have hPB : IsPullback (pullback.fst b p ≫ g) (pullback.snd b p)
          (Spec.map (CommRingCat.ofHom φ)) f' :=
        ((IsPullback.of_hasPullback b p).flip.paste_vert hf.flip).flip
      exact PhilipponEtaleFiniteModelFieldComparison.bijective_restrict_constant_succ_of_finite_curve_model
        φ f g b hf hdimY p U hne (AddCommGrpCat.of A)
        (compareSmooth f' hdimZ (pullback.fst b p ≫ g) (pullback.snd b p) hPB) n)
  exact all r hdim s a h q

end PhilipponEtaleCurveComparisonReduction

end

section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

theorem solution
    (R L E : Type u) [CommRing R] [Field L] [IsAlgClosed L] [Field E] [IsAlgClosed E]
    (φ : L →+* E) (v : Spec (.of L) ⟶ Spec (.of R)) {P T : Scheme.{u}}
    (r : P ⟶ Spec (.of L)) (d : P ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R))
    (hP : IsPullback r d v (ProjSpace.π R 1)) (j : T ⟶ Spec (.of E)) (a : T ⟶ P)
    (hT : IsPullback j a (Spec.map (CommRingCat.ofHom φ)) r)
    {Y : Scheme.{u}} (p : Y ⟶ P) [IsFinite p] (N : ℕ) (hN : N.Prime)
    (hNinv : (N : L) ≠ 0) (q : ℕ) :
    Function.Bijective (PhilipponEtalePrimeTorsionComparison.restrict (pullback.snd a p)
      ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} (ZMod N)))) (q + 1)) := by
  let b := pullback.snd a p
  let t := pullback.fst a p ≫ j
  have hY : IsPullback t b (Spec.map (CommRingCat.ofHom φ)) (p ≫ r) :=
    ((IsPullback.of_hasPullback a p).flip.paste_vert hT.flip).flip
  let : IsProper r := MorphismProperty.of_isPullback hP.flip (inferInstance : IsProper (ProjSpace.π R 1))
  have dimY := PhilipponFiniteProjectiveLineDimension.dimension_le_one_of_finite_projectiveLine_cover v r d hP p
  refine PhilipponEtaleCurveComparisonReduction.bijective_restrict_of_smooth_curves
    φ (ULift.{u} (ZMod N)) (p ≫ r) dimY t b hY ?_ (q + 1)
  intro C D _ f _ _ hdim g c hc n
  exact AlgebraicGeometry.Scheme.bijective_etale_cyclic_cohomology_prime_to_characteristic_on_smooth_proper_curve L E φ f hdim g c hc N hN hNinv n

end

end
