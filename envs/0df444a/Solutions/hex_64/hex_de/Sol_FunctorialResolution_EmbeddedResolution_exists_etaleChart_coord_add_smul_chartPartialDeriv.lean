-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.exists_etaleChart_coord_add_smul_chartPartialDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:50:08.765874+00:00
-- url     : https://prove2.me/submissions/73fa3969-ffae-48b3-a1fc-031641d330e0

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
import Theorems.hex_c8.hex_f4.Thm_FunctorialResolution_EmbeddedResolution_exists_etaleChart_coord_add_smul
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_25.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_algebra_formallyEtale
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_ba.hex_47.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_etaleCoordinates_coord
import Theorems.hex_c4.hex_55.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_isScalarTower
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_61.hex_1a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_eq_sum_smul_partialDeriv
import Theorems.hex_91.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_coordBasis_apply
import Theorems.hex_b2.hex_62.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_inducedBasis_apply
import Theorems.hex_d7.hex_09.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_tensorKaehlerBasis_mapBaseChange
import Theorems.hex_d8.hex_09.Thm_FunctorialResolution_EmbeddedResolution_algebraMap_sectionsAlgebra
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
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
private theorem chartPartialDeriv_coord (hV : IsAffineOpen V) (c : EtaleChart p V n)
    (j i : Fin n) :
    chartPartialDeriv hV c j (c.coord i) = if i = j then (1 : Γ(X, V)) else 0 := by
  by_cases h : i = j
  · rw [if_pos h, ← h]
    exact chartPartialDeriv_coord_self hV c i
  · rw [if_neg h]
    exact chartPartialDeriv_coord_of_ne hV c j i (fun hc => h hc.symm)
omit [AlgebraicGeometry.Smooth p] in
private theorem chartPartialDeriv_add_algebraMap_mul (hV : IsAffineOpen V) (c : EtaleChart p V n)
    (j : Fin n) (a b : Γ(X, V)) (t : k) :
    chartPartialDeriv hV c j (a + sectionsAlgebraMap k p V t * b) =
      chartPartialDeriv hV c j a + sectionsAlgebraMap k p V t * chartPartialDeriv hV c j b := by
  let instk : Algebra k Γ(X, V) := sectionsAlgebra k p V
  let instc : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.isScalarTower
  have instFormallyEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.algebra_formallyEtale hV
  have hk : algebraMap k Γ(X, V) = sectionsAlgebraMap k p V := algebraMap_sectionsAlgebra k p V
  have h3 : EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)
      (sectionsAlgebraMap k p V t) = 0 := by
    rw [← hk]
    simp
  show EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)
      (a + sectionsAlgebraMap k p V t * b)
    = EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) a
      + sectionsAlgebraMap k p V t *
        EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) b
  simp [Derivation.leibniz, h3]
omit [AlgebraicGeometry.Smooth p] in
private theorem chartPartialDeriv_chainRule_of_same_rank (hV : IsAffineOpen V)
    (c c' : EtaleChart p V n) (j : Fin n) (f : Γ(X, V)) :
    chartPartialDeriv hV c' j f =
      ∑ i : Fin n, chartPartialDeriv hV c' j (c.coord i) * chartPartialDeriv hV c i f :=
  chartPartialDeriv_chainRule hV c c' j f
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
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (hV : IsAffineOpen V)
    (c : EtaleChart p V n) (j₁ j₂ : Fin n) (hj : j₁ ≠ j₂) (t : k) :
    ∃ c' : EtaleChart p V n,
      c'.coord j₂ = c.coord j₂ + sectionsAlgebraMap k p V t * c.coord j₁ ∧
      (∀ j : Fin n, j ≠ j₂ → c'.coord j = c.coord j) ∧
      (∀ f : Γ(X, V),
        chartPartialDeriv hV c' j₁ f =
          chartPartialDeriv hV c j₁ f -
            sectionsAlgebraMap k p V t * chartPartialDeriv hV c j₂ f) ∧
      (∀ (j : Fin n) (f : Γ(X, V)), j ≠ j₁ →
        chartPartialDeriv hV c' j f = chartPartialDeriv hV c j f) := by
  classical
  obtain ⟨c', h1, h2⟩ := exists_etaleChart_coord_add_smul hV c j₁ j₂ hj t
  have hc1 : c'.coord j₁ = c.coord j₁ := h2 j₁ hj
  have hB : ∀ j : Fin n, chartPartialDeriv hV c' j (c.coord j₂) =
      chartPartialDeriv hV c' j (c'.coord j₂) -
        sectionsAlgebraMap k p V t * chartPartialDeriv hV c' j (c.coord j₁) := by
    intro j
    have happ : chartPartialDeriv hV c' j (c'.coord j₂) =
        chartPartialDeriv hV c' j (c.coord j₂) +
          sectionsAlgebraMap k p V t * chartPartialDeriv hV c' j (c.coord j₁) := by
      rw [h1]
      exact chartPartialDeriv_add_algebraMap_mul hV c' j (c.coord j₂) (c.coord j₁) t
    exact eq_sub_of_add_eq happ.symm
  have hgen : ∀ j i : Fin n, chartPartialDeriv hV c' j (c.coord i) =
      (if i = j then (1 : Γ(X, V)) else 0) -
        (if i = j₂ then (if j = j₁ then sectionsAlgebraMap k p V t else 0) else 0) := by
    intro j i
    by_cases hi : i = j₂
    · rw [hi, hB j, ← hc1, chartPartialDeriv_coord hV c' j j₂, chartPartialDeriv_coord hV c' j j₁]
      by_cases hjj : j = j₁
      · simp [hjj]
      · simp [hjj, Ne.symm hjj]
    · rw [← h2 i hi, chartPartialDeriv_coord hV c' j i, if_neg hi, sub_zero]
  refine ⟨c', h1, h2, ?_, ?_⟩
  · intro f
    rw [chartPartialDeriv_chainRule_of_same_rank hV c c' j₁ f]
    have hterm : ∀ i : Fin n,
        chartPartialDeriv hV c' j₁ (c.coord i) * chartPartialDeriv hV c i f =
          (if i = j₁ then chartPartialDeriv hV c j₁ f else 0) +
            (if i = j₂ then
              -(sectionsAlgebraMap k p V t * chartPartialDeriv hV c j₂ f) else 0) := by
      intro i
      rw [hgen j₁ i]
      by_cases hi1 : i = j₁
      · simp [hi1, hj]
      · by_cases hi2 : i = j₂
        · simp [hi2, Ne.symm hj]
        · simp [hi1, hi2]
    simp only [hterm]
    simp [Finset.sum_add_distrib, sub_eq_add_neg]
  · intro j f hjne
    rw [chartPartialDeriv_chainRule_of_same_rank hV c c' j f]
    have hterm : ∀ i : Fin n,
        chartPartialDeriv hV c' j (c.coord i) * chartPartialDeriv hV c i f =
          (if i = j then chartPartialDeriv hV c j f else 0) := by
      intro i
      rw [hgen j i, if_neg hjne, ite_self, sub_zero]
      by_cases hi : i = j
      · simp [hi]
      · simp [hi]
    simp only [hterm]
    simp
end FunctorialResolution.EmbeddedResolution
