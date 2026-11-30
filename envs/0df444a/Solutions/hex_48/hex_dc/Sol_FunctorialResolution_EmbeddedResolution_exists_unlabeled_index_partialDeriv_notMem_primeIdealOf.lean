-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.exists_unlabeled_index_partialDeriv_notMem_primeIdealOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:28:45.238779+00:00
-- url     : https://prove2.me/submissions/0bf3ff6e-017c-449d-b166-2b7d0619fc94

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_AdaptedParameters
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_6a.hex_81.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateSubscheme
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_47.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_FormallyEtaleCoordinates
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_37.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsAddHypersurface
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_e4.hex_4f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_JacobianChartChange
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_25.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_algebra_formallyEtale
import Theorems.hex_9d.hex_cc.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_C
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_49.hex_91.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coord_restrict
import Theorems.hex_ba.hex_47.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_etaleCoordinates_coord
import Theorems.hex_7d.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ideal_eq_span_coord
import Theorems.hex_c4.hex_55.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_isScalarTower
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_11.hex_cf.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_coord
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_61.hex_1a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_eq_sum_smul_partialDeriv
import Theorems.hex_f9.hex_3e.Thm_FunctorialResolution_EmbeddedResolution_HasStrictNormalCrossingsWith_exists_etaleChart
import Theorems.hex_74.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_InStrictNormalCrossingPositionAt_exists_etaleChart
import Theorems.hex_91.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_coordBasis_apply
import Theorems.hex_b2.hex_62.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_inducedBasis_apply
import Theorems.hex_d7.hex_09.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_tensorKaehlerBasis_mapBaseChange
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_22.hex_14.Thm_FunctorialResolution_EmbeddedResolution_coord_mem_nonZeroDivisors
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_d1.hex_d7.Thm_FunctorialResolution_EmbeddedResolution_exists_etaleChart
import Theorems.hex_67.hex_7a.Thm_FunctorialResolution_EmbeddedResolution_ideal_eq_span_image_map_of_le
import Theorems.hex_e3.hex_a9.Thm_FunctorialResolution_EmbeddedResolution_ideal_le_primeIdealOf
import Theorems.hex_92.hex_22.Thm_FunctorialResolution_EmbeddedResolution_mem_basicOpen_of_notMem_primeIdealOf
import Theorems.hex_b4.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_notMem_basicOpen_of_mem_primeIdealOf
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_d8.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_restrict_coordIdeal_of_le
import Theorems.hex_c6.hex_e7.Thm_P2M_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_comap___a4ce28546e44
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.coordBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.inducedBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.tensorKaehlerBasis_mapBaseChange
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


section
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem notMem_support_of_restrictIdeal_eq_top_of_mem {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {U : Y.Opens} (h : restrictIdeal I U = ⊤) {y : Y} (hyU : y ∈ U) : y ∉ I.support := by
  intro hy
  have h1 : (⟨y, hyU⟩ : ↥U) ∈ (I.comap U.ι).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    exact hy
  rw [← restrictIdeal_eq_comap_ι, h, AlgebraicGeometry.Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨y, hyU⟩ : ↥U) ∈ ((⊥ : TopologicalSpace.Closeds ↥U) : Set ↥U) := h1
  simp at h2
private theorem exists_isUnit_mul_of_span_singleton_eq {R : Type*} [CommRing R] {y z : R}
    (hy : y ∈ nonZeroDivisors R) (hsp : Ideal.span {z} = Ideal.span {y}) :
    ∃ u : R, IsUnit u ∧ z = u * y := by
  have hz : z ∈ Ideal.span {y} := by
    rw [← hsp]
    exact Ideal.mem_span_singleton_self z
  have hy' : y ∈ Ideal.span {z} := by
    rw [hsp]
    exact Ideal.mem_span_singleton_self y
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hy'
  have hsub : (b * u - 1) * y = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hu, hb, sub_self]
  have hcancel : ∀ w : R, w * y = 0 → w = 0 := (mem_nonZeroDivisors_iff.mp hy).2
  have h1 : b * u - 1 = 0 := hcancel _ hsub
  have h2 : b * u = 1 := by
    rw [sub_eq_zero] at h1
    exact h1
  have h3 : u * b = 1 := by
    rw [mul_comm]
    exact h2
  exact ⟨u, ⟨⟨u, b, h3, h2⟩, rfl⟩, hu.symm⟩
private theorem repr_sum_smul_apply {ι₀ : Type*} [Fintype ι₀]
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis ι₀ R M) (cc : ι₀ → R) (i : ι₀) :
    b.repr (∑ j : ι₀, cc j • b j) i = cc i := by
  rw [Module.Basis.repr_sum_self]
private theorem basisKaehler_repr_kaehlerMap (k₀ : Type*) [CommRing k₀] (ι₀ : Type*) [Fintype ι₀]
    [DecidableEq ι₀] (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
    [Algebra k₀ S] [Algebra k₀ S'] [Algebra (MvPolynomial ι₀ k₀) S]
    [Algebra (MvPolynomial ι₀ k₀) S'] [Algebra S S']
    [IsScalarTower k₀ (MvPolynomial ι₀ k₀) S] [IsScalarTower k₀ (MvPolynomial ι₀ k₀) S']
    [IsScalarTower k₀ S S'] [IsScalarTower (MvPolynomial ι₀ k₀) S S']
    [Algebra.FormallyEtale (MvPolynomial ι₀ k₀) S]
    [Algebra.FormallyEtale (MvPolynomial ι₀ k₀) S']
    (ω : KaehlerDifferential k₀ S) (i : ι₀) :
    (EtaleCoordinates.basisKaehler k₀ ι₀ S').repr (KaehlerDifferential.map k₀ k₀ S S' ω) i
      = algebraMap S S' ((EtaleCoordinates.basisKaehler k₀ ι₀ S).repr ω i) := by
  have hb : ∀ j : ι₀,
      KaehlerDifferential.map k₀ k₀ S S' (EtaleCoordinates.basisKaehler k₀ ι₀ S j)
        = EtaleCoordinates.basisKaehler k₀ ι₀ S' j := by
    intro j
    simp only [EtaleCoordinates.basisKaehler_apply, KaehlerDifferential.map_D,
      EtaleCoordinates.algebraMap_coord]
  have hω : ω = ∑ j : ι₀, (EtaleCoordinates.basisKaehler k₀ ι₀ S).repr ω j •
      EtaleCoordinates.basisKaehler k₀ ι₀ S j :=
    ((EtaleCoordinates.basisKaehler k₀ ι₀ S).sum_repr ω).symm
  have key : KaehlerDifferential.map k₀ k₀ S S' ω
      = ∑ j : ι₀, algebraMap S S' ((EtaleCoordinates.basisKaehler k₀ ι₀ S).repr ω j) •
        EtaleCoordinates.basisKaehler k₀ ι₀ S' j := by
    conv_lhs => rw [hω]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_smul, hb j]
    exact algebra_compatible_smul S' ((EtaleCoordinates.basisKaehler k₀ ι₀ S).repr ω j)
      (EtaleCoordinates.basisKaehler k₀ ι₀ S' j)
  rw [key]
  exact repr_sum_smul_apply (EtaleCoordinates.basisKaehler k₀ ι₀ S')
    (fun j => algebraMap S S' ((EtaleCoordinates.basisKaehler k₀ ι₀ S).repr ω j)) i
variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  [AlgebraicGeometry.Smooth p] {V : X.Opens} {n : ℕ}
private theorem derivation_sum_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (D : ι → Derivation R A A) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      simp [ih]
omit [AlgebraicGeometry.Smooth p] in
private theorem chartPartialDeriv_chainRule {W : X.Opens} (hW : IsAffineOpen W) {n₁ n₂ : ℕ}
    (c₁ : EtaleChart p W n₁) (c₂ : EtaleChart p W n₂) (j : Fin n₂) (f : Γ(X, W)) :
    chartPartialDeriv hW c₂ j f =
      ∑ i : Fin n₁, chartPartialDeriv hW c₂ j (c₁.coord i) * chartPartialDeriv hW c₁ i f := by
  classical
  let instk : Algebra k Γ(X, W) := sectionsAlgebra k p W
  obtain ⟨D, hD⟩ : ∃ D : Derivation k Γ(X, W) Γ(X, W),
      ∀ z : Γ(X, W), D z = chartPartialDeriv hW c₂ j z := by
    let instc₂ : Algebra (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) := c₂.algebra
    have instT₂ : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) :=
      c₂.isScalarTower
    have instFE₂ : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) :=
      c₂.algebra_formallyEtale hW
    exact ⟨EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n₂)) Γ(X, W) (ULift.up j),
      fun _ => rfl⟩
  let instc₁ : Algebra (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) := c₁.algebra
  have instT₁ : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) :=
    c₁.isScalarTower
  have instFE₁ : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) :=
    c₁.algebra_formallyEtale hW
  have hcoord : ∀ i : ULift.{u} (Fin n₁),
      EtaleCoordinates.coord k (ULift.{u} (Fin n₁)) Γ(X, W) i = c₁.coord i.down := by
    rintro ⟨i⟩
    exact c₁.etaleCoordinates_coord i
  have hpd : ∀ i : ULift.{u} (Fin n₁),
      EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n₁)) Γ(X, W) i f =
        chartPartialDeriv hW c₁ i.down f := by
    rintro ⟨i⟩
    rfl
  have hsum := EtaleCoordinates.eq_sum_smul_partialDeriv k (ULift.{u} (Fin n₁)) Γ(X, W) D
  have happ : D f = ∑ i : ULift.{u} (Fin n₁),
      D (EtaleCoordinates.coord k (ULift.{u} (Fin n₁)) Γ(X, W) i) *
        EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n₁)) Γ(X, W) i f := by
    conv_lhs => rw [hsum]
    rw [derivation_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hbij : Function.Bijective (fun i : ULift.{u} (Fin n₁) => i.down) := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ hab
      exact congrArg ULift.up hab
    · intro b
      exact ⟨ULift.up b, rfl⟩
  rw [← hD f, happ]
  refine Fintype.sum_bijective (fun i : ULift.{u} (Fin n₁) => i.down) hbij _ _ ?_
  intro i
  rw [hcoord i, hpd i, hD]
omit [AlgebraicGeometry.Smooth p] in
private theorem chartPartialDeriv_coord_self (hV : IsAffineOpen V) (c : EtaleChart p V n)
    (j : Fin n) : chartPartialDeriv hV c j (c.coord j) = 1 := by
  let instk : Algebra k Γ(X, V) := sectionsAlgebra k p V
  let instc : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.isScalarTower
  have instFormallyEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.algebra_formallyEtale hV
  have hcoord : EtaleCoordinates.coord k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) = c.coord j :=
    c.etaleCoordinates_coord j
  show EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (c.coord j) = 1
  rw [← hcoord]
  exact EtaleCoordinates.partialDeriv_coord_self k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)
omit [AlgebraicGeometry.Smooth p] in
private theorem chartPartialDeriv_coord_of_ne (hV : IsAffineOpen V) (c : EtaleChart p V n)
    (j i : Fin n) (h : j ≠ i) : chartPartialDeriv hV c j (c.coord i) = 0 := by
  let instk : Algebra k Γ(X, V) := sectionsAlgebra k p V
  let instc : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.isScalarTower
  have instFormallyEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.algebra_formallyEtale hV
  have hcoord : EtaleCoordinates.coord k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up i) = c.coord i :=
    c.etaleCoordinates_coord i
  show EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (c.coord i) = 0
  rw [← hcoord]
  refine EtaleCoordinates.partialDeriv_coord_of_ne k (ULift.{u} (Fin n)) Γ(X, V)
    (ULift.up j) (ULift.up i) ?_
  intro hcon
  exact h (congrArg ULift.down hcon)
omit [AlgebraicGeometry.Smooth p] in
private theorem chartPartialDeriv_mul (hV : IsAffineOpen V) (c : EtaleChart p V n) (j : Fin n)
    (a b : Γ(X, V)) :
    chartPartialDeriv hV c j (a * b) =
      a * chartPartialDeriv hV c j b + b * chartPartialDeriv hV c j a := by
  let instk : Algebra k Γ(X, V) := sectionsAlgebra k p V
  let instc : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.isScalarTower
  have instFormallyEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.algebra_formallyEtale hV
  show EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (a * b)
    = a * EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) b
      + b * EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) a
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
omit [AlgebraicGeometry.Smooth p] in
private theorem etaleChart_restrict_coordRingHom (c : EtaleChart p V n) {W : X.Opens}
    (hWV : W ≤ V) :
    (c.restrict hWV).coordRingHom =
      ((X.presheaf.map (homOfLE hWV).op).hom).comp c.coordRingHom := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · rw [RingHom.comp_apply, EtaleChart.coordRingHom_C, EtaleChart.coordRingHom_C,
      FunctorialResolution.EmbeddedResolution.sectionsAlgebraMap_restrict_apply]
  · obtain ⟨i⟩ := i
    rw [RingHom.comp_apply, EtaleChart.coordRingHom_X, EtaleChart.coordRingHom_X]
    exact FunctorialResolution.EmbeddedResolution.EtaleChart.coord_restrict c hWV i
omit [AlgebraicGeometry.Smooth p] in
private theorem map_chartPartialDeriv_restrict (hV : IsAffineOpen V) (c : EtaleChart p V n)
    {W : X.Opens} (hW : IsAffineOpen W) (hWV : W ≤ V) (j : Fin n) (f : Γ(X, V)) :
    (X.presheaf.map (homOfLE hWV).op).hom (chartPartialDeriv hV c j f)
      = chartPartialDeriv hW (c.restrict hWV) j
          ((X.presheaf.map (homOfLE hWV).op).hom f) := by
  let instkV : Algebra k Γ(X, V) := sectionsAlgebra k p V
  let instkW : Algebra k Γ(X, W) := sectionsAlgebra k p W
  let instcV : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  let instcW : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.restrict hWV).algebra
  let instVW : Algebra Γ(X, V) Γ(X, W) :=
    (X.presheaf.map (homOfLE hWV).op).hom.toAlgebra
  have instScalarTowerMvPolynomial : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.isScalarTower
  have instTW : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.restrict hWV).isScalarTower
  have instFEV : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.algebra_formallyEtale hV
  have instFEW : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.restrict hWV).algebra_formallyEtale hW
  have halg : ∀ z : Γ(X, V),
      algebraMap Γ(X, V) Γ(X, W) z = (X.presheaf.map (homOfLE hWV).op).hom z := fun _ => rfl
  have instTkVW : IsScalarTower k Γ(X, V) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg]
      exact (FunctorialResolution.EmbeddedResolution.sectionsAlgebraMap_restrict_apply k p hWV a).symm
  have instTPVW : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun z => by
      rw [halg]
      show (c.restrict hWV).coordRingHom z
        = (X.presheaf.map (homOfLE hWV).op).hom (c.coordRingHom z)
      rw [etaleChart_restrict_coordRingHom c hWV]
      rfl
  have key : algebraMap Γ(X, V) Γ(X, W)
      ((EtaleCoordinates.basisKaehler k (ULift.{u} (Fin n)) Γ(X, V)).repr
        (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j))
      = (EtaleCoordinates.basisKaehler k (ULift.{u} (Fin n)) Γ(X, W)).repr
        (KaehlerDifferential.D k Γ(X, W) (algebraMap Γ(X, V) Γ(X, W) f)) (ULift.up j) := by
    rw [← KaehlerDifferential.map_D k k Γ(X, V) Γ(X, W)]
    exact (basisKaehler_repr_kaehlerMap k (ULift.{u} (Fin n)) Γ(X, V) Γ(X, W)
      (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j)).symm
  have hl : chartPartialDeriv hV c j f
      = (EtaleCoordinates.basisKaehler k (ULift.{u} (Fin n)) Γ(X, V)).repr
        (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j) := rfl
  have hr : chartPartialDeriv hW (c.restrict hWV) j
      ((X.presheaf.map (homOfLE hWV).op).hom f)
      = (EtaleCoordinates.basisKaehler k (ULift.{u} (Fin n)) Γ(X, W)).repr
        (KaehlerDifferential.D k Γ(X, W) ((X.presheaf.map (homOfLE hWV).op).hom f))
        (ULift.up j) := rfl
  rw [hl, hr, ← halg]
  exact key
private theorem map_mem_primeIdealOf_of_mem_of_le {V₁ W₁ : X.Opens} (hV₁ : IsAffineOpen V₁)
    (hW₁ : IsAffineOpen W₁) (hle : W₁ ≤ V₁) {y : X} (hyV : y ∈ V₁) (hyW : y ∈ W₁)
    (f : Γ(X, V₁)) (hf : f ∈ (hV₁.primeIdealOf ⟨y, hyV⟩).asIdeal) :
    (X.presheaf.map (homOfLE hle).op).hom f ∈ (hW₁.primeIdealOf ⟨y, hyW⟩).asIdeal := by
  by_contra hcon
  have h1 : y ∈ X.basicOpen ((X.presheaf.map (homOfLE hle).op).hom f) :=
    mem_basicOpen_of_notMem_primeIdealOf hW₁ hyW _ hcon
  have hgerm : (X.presheaf.germ W₁ y hyW).hom ((X.presheaf.map (homOfLE hle).op).hom f)
      = (X.presheaf.germ V₁ y hyV).hom f := by
    simp
  have h2 : y ∈ X.basicOpen f := by
    rw [X.mem_basicOpen f y hyV, ← hgerm]
    exact (X.mem_basicOpen _ y hyW).mp h1
  exact notMem_basicOpen_of_mem_primeIdealOf hV₁ hyV f hf h2
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  [AlgebraicGeometry.Smooth p] {V : X.Opens} {n : ℕ}
omit [AlgebraicGeometry.Smooth p]
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution
    (hV : IsAffineOpen V) (c : EtaleChart p V n) {x : X} (hx : x ∈ V)
    (N : List X.IdealSheafData) (γ : ℕ → Option (Fin n)) (H : X.IdealSheafData)
    (g : Γ(X, V)) (hγ : IsCoordLabeling c γ N) (_hinj : LabelingInjective γ N.length)
    (hsnc : InStrictNormalCrossingPositionAt p (H :: N) x) (hg : H.ideal ⟨V, hV⟩ = Ideal.span {g})
    (hxH : x ∈ H.support)
    (hxN : ∀ i : ℕ, ∀ hi : i < N.length, ∀ j : Fin n,
      γ i = some j → x ∈ (N[i]'hi).support) :
    letI : Algebra k Γ(X, V) := sectionsAlgebra k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.isScalarTower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.algebra_formallyEtale hV
    ∃ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) ∧
      EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) g ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  classical
  show ∃ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) ∧
      chartPartialDeriv hV c j g ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  by_contra hcon
  have hall : ∀ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) →
      chartPartialDeriv hV c j g ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    by_contra hm
    exact hcon ⟨j, hj, hm⟩
  obtain ⟨U, hxU, m, c₂, alab, hainj, hanone, hasome⟩ := hsnc.exists_etaleChart
  have hlen0 : 0 < (H :: N).length := by
    rw [List.length_cons]
    omega
  have hHget : (H :: N)[0]'hlen0 = H := rfl
  obtain ⟨t, hat⟩ : ∃ t : Fin m, alab 0 = some t := by
    rcases hopt : alab 0 with _ | t
    · exfalso
      have htop : restrictIdeal ((H :: N)[0]'hlen0) U = ⊤ := hanone 0 hlen0 hopt
      rw [hHget] at htop
      exact (notMem_support_of_restrictIdeal_eq_top_of_mem H htop hxU) hxH
    · exact ⟨t, rfl⟩
  have hHU : restrictIdeal H U = c₂.coordIdeal {t} := by
    have h1 := hasome 0 hlen0 t hat
    rwa [hHget] at h1
  have hxUV : x ∈ (U ⊓ V : X.Opens) := ⟨hxU, hx⟩
  obtain ⟨fW, hfWle, hxfW⟩ := hV.exists_basicOpen_le (⟨x, hxUV⟩ : (U ⊓ V : X.Opens)) hx
  obtain ⟨W, hWaff, hWV, hWU, hxW⟩ :
      ∃ W : X.Opens, IsAffineOpen W ∧ W ≤ V ∧ W ≤ U ∧ x ∈ W :=
    ⟨X.basicOpen fW, hV.basicOpen fW, X.basicOpen_le fW,
      le_trans hfWle inf_le_left, hxfW⟩
  have hHW : restrictIdeal H W = (c₂.restrict hWU).coordIdeal {t} :=
    restrictIdeal_eq_restrict_coordIdeal_of_le hWU c₂ H {t} hHU
  have hHidW : H.ideal ⟨W, hWaff⟩ = Ideal.span {(c₂.restrict hWU).coord t} := by
    have h1 := (c₂.restrict hWU).ideal_eq_span_coord hWaff H {t} hHW
    rwa [Finset.coe_singleton, Set.image_singleton] at h1
  have hgW : H.ideal ⟨W, hWaff⟩
      = Ideal.span {(X.presheaf.map (homOfLE hWV).op).hom g} := by
    have h1 := ideal_eq_span_image_map_of_le H hV hWaff hWV {g} hg
    rwa [Set.image_singleton] at h1
  obtain ⟨u, hu, hgu⟩ := exists_isUnit_mul_of_span_singleton_eq
    (coord_mem_nonZeroDivisors hWaff (c₂.restrict hWU) t) (hgW.symm.trans hHidW)
  have hyq : (c₂.restrict hWU).coord t ∈ (hWaff.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    refine ideal_le_primeIdealOf H hWaff hxW hxH ?_
    rw [hHidW]
    exact Ideal.mem_span_singleton_self _
  have hlabel : ∀ j : Fin n, (∃ i : ℕ, i < N.length ∧ γ i = some j) →
      chartPartialDeriv hWaff (c₂.restrict hWU) t ((c.restrict hWV).coord j) ∈
        (hWaff.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    rintro j ⟨i, hi, hγi⟩
    have hNV : restrictIdeal (N[i]'hi) V = c.coordIdeal {j} := (hγ i hi).2 j hγi
    have hNW : restrictIdeal (N[i]'hi) W = (c.restrict hWV).coordIdeal {j} :=
      restrictIdeal_eq_restrict_coordIdeal_of_le hWV c (N[i]'hi) {j} hNV
    have hNidW : (N[i]'hi).ideal ⟨W, hWaff⟩
        = Ideal.span {(c.restrict hWV).coord j} := by
      have h1 := (c.restrict hWV).ideal_eq_span_coord hWaff (N[i]'hi) {j} hNW
      rwa [Finset.coe_singleton, Set.image_singleton] at h1
    have hilen : i + 1 < (H :: N).length := by
      rw [List.length_cons]
      omega
    have hNget : (H :: N)[i + 1]'hilen = N[i]'hi := rfl
    obtain ⟨s, has⟩ : ∃ s : Fin m, alab (i + 1) = some s := by
      rcases hopt : alab (i + 1) with _ | s
      · exfalso
        have htop := hanone (i + 1) hilen hopt
        rw [hNget] at htop
        exact (notMem_support_of_restrictIdeal_eq_top_of_mem (N[i]'hi) htop hxU) (hxN i hi j hγi)
      · exact ⟨s, rfl⟩
    have hst : s ≠ t := by
      intro heq
      have h0 : (0 : ℕ) = i + 1 :=
        hainj 0 hlen0 (i + 1) hilen t hat (by rw [has, heq])
      omega
    have hNU : restrictIdeal (N[i]'hi) U = c₂.coordIdeal {s} := by
      have h1 := hasome (i + 1) hilen s has
      rwa [hNget] at h1
    have hNW2 : restrictIdeal (N[i]'hi) W = (c₂.restrict hWU).coordIdeal {s} :=
      restrictIdeal_eq_restrict_coordIdeal_of_le hWU c₂ (N[i]'hi) {s} hNU
    have hNidW2 : (N[i]'hi).ideal ⟨W, hWaff⟩
        = Ideal.span {(c₂.restrict hWU).coord s} := by
      have h1 := (c₂.restrict hWU).ideal_eq_span_coord hWaff (N[i]'hi) {s} hNW2
      rwa [Finset.coe_singleton, Set.image_singleton] at h1
    obtain ⟨v, _, hvj⟩ := exists_isUnit_mul_of_span_singleton_eq
      (coord_mem_nonZeroDivisors hWaff (c₂.restrict hWU) s) (hNidW.symm.trans hNidW2)
    have hsq : (c₂.restrict hWU).coord s ∈ (hWaff.primeIdealOf ⟨x, hxW⟩).asIdeal := by
      refine ideal_le_primeIdealOf (N[i]'hi) hWaff hxW (hxN i hi j hγi) ?_
      rw [hNidW2]
      exact Ideal.mem_span_singleton_self _
    rw [hvj, chartPartialDeriv_mul,
      chartPartialDeriv_coord_of_ne hWaff (c₂.restrict hWU) t s (Ne.symm hst),
      mul_zero, zero_add]
    exact Ideal.mul_mem_right _ _ hsq
  have hdecomp := chartPartialDeriv_chainRule hWaff (c.restrict hWV) (c₂.restrict hWU) t
    ((X.presheaf.map (homOfLE hWV).op).hom g)
  have hsum : chartPartialDeriv hWaff (c₂.restrict hWU) t
      ((X.presheaf.map (homOfLE hWV).op).hom g)
      ∈ (hWaff.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    rw [hdecomp]
    refine Ideal.sum_mem _ fun i _ => ?_
    by_cases hlab : ∃ l : ℕ, l < N.length ∧ γ l = some i
    · exact Ideal.mul_mem_right _ _ (hlabel i hlab)
    · refine Ideal.mul_mem_left _ _ ?_
      have hunlab : ∀ l : ℕ, l < N.length → γ l ≠ some i := by
        intro l hl hcon2
        exact hlab ⟨l, hl, hcon2⟩
      have h1 := hall i hunlab
      have h2 := map_mem_primeIdealOf_of_mem_of_le hV hWaff hWV hx hxW _ h1
      rw [map_chartPartialDeriv_restrict hV c hWaff hWV i g] at h2
      exact h2
  have hgt : chartPartialDeriv hWaff (c₂.restrict hWU) t
      ((X.presheaf.map (homOfLE hWV).op).hom g)
      = u * 1 + (c₂.restrict hWU).coord t *
        chartPartialDeriv hWaff (c₂.restrict hWU) t u := by
    rw [hgu, chartPartialDeriv_mul, chartPartialDeriv_coord_self]
  rw [hgt] at hsum
  have huq : u ∈ (hWaff.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    have h2 : (c₂.restrict hWU).coord t *
        chartPartialDeriv hWaff (c₂.restrict hWU) t u
        ∈ (hWaff.primeIdealOf ⟨x, hxW⟩).asIdeal := Ideal.mul_mem_right _ _ hyq
    have h3 := Ideal.sub_mem _ hsum h2
    rwa [add_sub_cancel_right, mul_one] at h3
  exact (hWaff.primeIdealOf ⟨x, hxW⟩).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ huq hu)
end FunctorialResolution.EmbeddedResolution
