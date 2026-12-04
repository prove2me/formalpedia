-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.isMarked_balancedTunedIdeal_of_isStrictPullbackBlowupSeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:56:35.130581+00:00
-- url     : https://prove2.me/submissions/7e0747b3-0153-4740-a676-e6961b4e3418

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_62.hex_27.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupSmoothness
import Definitions.hex_34.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ControlledTransform
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_be.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_PowerContainmentAndOrderLocus
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_f1.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IdealSheafFlatComapInjective
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_6c.hex_c6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DescentHypotheses
import Definitions.hex_d9.hex_b1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DerivedAndCoverTriples
import Definitions.hex_fe.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_StrictPullbackBlowupSeq
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_1d.hex_f0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_CoverDescent
import Theorems.hex_a4.hex_93.Thm_FunctorialResolution_EmbeddedResolution_le_of_comap_le
import Theorems.hex_4e.hex_ff.Thm_P2M_FunctorialResolution_EmbeddedResolution_smooth_subscheme__comp_of_smooth_comap_comp_1852f845a513
import Theorems.hex_09.hex_1a.Thm_FunctorialResolution_EmbeddedResolution_hasStrictNormalCrossingsWith_of_comap
import Theorems.hex_0b.hex_2f.Thm_P2M_RH_AlgebraicGeometry_Scheme_IdealSheafData_comap_mul_ffd4b47c5064b9ee
import Theorems.hex_98.hex_48.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_pow
import Theorems.hex_d1.hex_bc.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_controlledTransform_zero
import Theorems.hex_3a.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_FlatDescentIdealSheaf_le_of_comap_le
import Theorems.hex_f2.hex_10.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_boundary_eq_comap_strictPullbackComparisonMap
import Theorems.hex_2b.hex_b2.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_center_eq_comap_strictPullbackComparisonMap
import Theorems.hex_75.hex_36.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_exceptionalIdeal_eq_comap_strictPullbackComparisonMap
import Theorems.hex_63.hex_f9.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ideal_eq_comap_controlledTransform
import Theorems.hex_b7.hex_96.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_length_eq_of_strictPullbackBlowupSeq
import Theorems.hex_09.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_strictPullbackComparisonMap_comp_blowupMorphism
import Theorems.hex_ec.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_strictPullbackComparisonMap_zero
import Theorems.hex_54.hex_73.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_surjective_strictPullbackComparisonMap
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_90.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_projectionToBase_succ
import Theorems.hex_c8.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_projectionToBase_zero
import Theorems.hex_29.hex_3c.Thm_FunctorialResolution_EmbeddedResolution_eq_of_isLocallyGeneratedByNonZeroDivisor_pow_mul_eq_mul
import Theorems.hex_c5.hex_ba.Thm_FunctorialResolution_EmbeddedResolution_existsUnique_pow_mul_eq_comap_of_isBlowupAlongIdealSheaf
import Theorems.hex_9f.hex_de.Thm_FunctorialResolution_EmbeddedResolution_isLocallyGeneratedByNonZeroDivisor_exceptionalIdeal
import Theorems.hex_16.hex_03.Thm_FunctorialResolution_EmbeddedResolution_le_pow_of_hasStrictNormalCrossingsWith
import Theorems.hex_03.hex_86.Thm_FunctorialResolution_EmbeddedResolution_smooth_comp_of_isBlowupAlongIdealSheaf
import Theorems.hex_63.hex_18.Thm_FunctorialResolution_EmbeddedResolution_support_subset_orderAtLeastLocus_of_le_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.controlledTransform_zero


section
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace FunctorialResolution.EmbeddedResolution
variable {A B C : Scheme.{u}}
private theorem smooth_markedBlowupSequenceData_projectionToBase_comp {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} [AlgebraicGeometry.Smooth p]
    (t : MarkedBlowupSequenceData p I m E) :
    ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.Smooth (t.proj i ≫ p) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [t.proj_zero]
      infer_instance
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have := ih (le_of_lt hj)
      have he : t.proj (j + 1) ≫ p = t.map j ≫ t.proj j ≫ p := by
        rw [t.proj_succ j, Category.assoc]
      rw [he]
      exact smooth_comp_of_isBlowupAlongIdealSheaf (t.center_snc j hj) (t.isBlowup j hj)
private theorem strictPullbackComparisonMap_comp_projectionToBase {k : Type u} [Field k] {X X' : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : BlowupSequenceData X}
    (t : MarkedBlowupSequenceData q (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackBlowupSeq g t.toMarkedSequenceOfBlowups.toSequenceOfBlowups d.toSequenceOfBlowups) :
    ∀ (i : ℕ) (hi : i ≤ t.length), t.strictPullbackComparisonMap D i hi ≫ d.projectionToBase i = t.proj i ≫ g := by
  intro i
  induction i with
  | zero =>
      intro hi
      rw [BlowupSequenceData.projectionToBase_zero, t.proj_zero]
      exact t.strictPullbackComparisonMap_zero D
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h1 : t.strictPullbackComparisonMap D (j + 1) hi ≫ d.map j = t.map j ≫ t.strictPullbackComparisonMap D j (le_of_lt hj) :=
        t.strictPullbackComparisonMap_comp_blowupMorphism D j hj
      have h2 : t.strictPullbackComparisonMap D j (le_of_lt hj) ≫ d.projectionToBase j = t.proj j ≫ g := ih (le_of_lt hj)
      calc t.strictPullbackComparisonMap D (j + 1) hi ≫ d.projectionToBase (j + 1)
          = t.strictPullbackComparisonMap D (j + 1) hi ≫ d.map j ≫ d.projectionToBase j := by rw [BlowupSequenceData.projectionToBase_succ]
        _ = (t.strictPullbackComparisonMap D (j + 1) hi ≫ d.map j) ≫ d.projectionToBase j := (Category.assoc _ _ _).symm
        _ = (t.map j ≫ t.strictPullbackComparisonMap D j (le_of_lt hj)) ≫ d.projectionToBase j := by rw [h1]
        _ = t.map j ≫ t.strictPullbackComparisonMap D j (le_of_lt hj) ≫ d.projectionToBase j := Category.assoc _ _ _
        _ = t.map j ≫ t.proj j ≫ g := by rw [h2]
        _ = (t.map j ≫ t.proj j) ≫ g := (Category.assoc _ _ _).symm
        _ = t.proj (j + 1) ≫ g := by rw [t.proj_succ j]
private theorem controlledTransform_le_center_pow {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : BlowupSequenceData X}
    (t : MarkedBlowupSequenceData (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackBlowupSeq g t.toMarkedSequenceOfBlowups.toSequenceOfBlowups d.toSequenceOfBlowups)
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      MaxContactFunctoriality.IsLocalIsomorphism (D.comp i (t.le_toSequenceOfBlowups_length hi)))
    (i : ℕ) (hi : i < t.length)
    (hmt : t.ideal i = (d.controlledTransform I m i).comap (t.strictPullbackComparisonMap D i (le_of_lt hi))) :
    d.controlledTransform I m i ≤ d.center i ^ m := by
  have : AlgebraicGeometry.Smooth (t.proj i ≫ g ≫ p) := smooth_markedBlowupSequenceData_projectionToBase_comp t i (le_of_lt hi)
  have hup : t.ideal i ≤ t.center i ^ m :=
    le_pow_of_hasStrictNormalCrossingsWith (t.proj i ≫ g ≫ p) (t.center i) (t.ideal i) (t.boundary i)
      (t.center_snc i hi) m (t.center_order i hi)
  have : AlgebraicGeometry.Surjective (t.strictPullbackComparisonMap D i (le_of_lt hi)) :=
    t.surjective_strictPullbackComparisonMap D i (le_of_lt hi)
  have hc : (d.center i).comap (t.strictPullbackComparisonMap D i (le_of_lt hi)) = t.center i :=
    (t.center_eq_comap_strictPullbackComparisonMap D i hi).symm
  refine le_of_comap_le (t.strictPullbackComparisonMap D i (le_of_lt hi)) (hcomp i (le_of_lt hi)) _ _ ?_
  calc (d.controlledTransform I m i).comap (t.strictPullbackComparisonMap D i (le_of_lt hi))
      = t.ideal i := hmt.symm
    _ ≤ t.center i ^ m := hup
    _ = ((d.center i).comap (t.strictPullbackComparisonMap D i (le_of_lt hi))) ^ m := by rw [hc]
    _ = (d.center i ^ m).comap (t.strictPullbackComparisonMap D i (le_of_lt hi)) :=
        (Scheme.IdealSheafData.comap_pow (d.center i) (t.strictPullbackComparisonMap D i (le_of_lt hi)) m).symm
private theorem ideal_eq_comap_controlledTransform {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : BlowupSequenceData X}
    (t : MarkedBlowupSequenceData (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackBlowupSeq g t.toMarkedSequenceOfBlowups.toSequenceOfBlowups d.toSequenceOfBlowups)
    (hNd : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      MaxContactFunctoriality.IsLocalIsomorphism (D.comp i (t.le_toSequenceOfBlowups_length hi))) :
    ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.controlledTransform I m i).comap (t.strictPullbackComparisonMap D i hi) := by
  have hlen : t.length = d.length := t.length_eq_of_strictPullbackBlowupSeq D
  intro i
  induction i with
  | zero =>
      intro hi
      have h0 : t.strictPullbackComparisonMap D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.strictPullbackComparisonMap_zero D
      calc t.ideal 0 = (I.comap g).comap t.isoZero.hom := t.ideal_zero
        _ = I.comap (t.isoZero.hom ≫ g) := by rw [← Scheme.IdealSheafData.comap_comp]
        _ = I.comap (t.strictPullbackComparisonMap D 0 hi ≫ d.isoZero.hom) := by rw [h0]
        _ = (I.comap d.isoZero.hom).comap (t.strictPullbackComparisonMap D 0 hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
        _ = (d.controlledTransform I m 0).comap (t.strictPullbackComparisonMap D 0 hi) := by rw [BlowupSequenceData.controlledTransform_zero]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have hmj : t.ideal j = (d.controlledTransform I m j).comap (t.strictPullbackComparisonMap D j (le_of_lt hj)) :=
        ih (le_of_lt hj)
      have hle : d.controlledTransform I m j ≤ d.center j ^ m :=
        controlledTransform_le_center_pow t D hcomp j hj hmj
      have hjd : j < d.length := by rw [← hlen]; exact hj
      have hjd1 : j + 1 ≤ d.length := hjd
      have : IsLocallyNoetherian (d.obj (j + 1)) := hNd (j + 1) hjd1
      obtain ⟨B, hB, -⟩ := existsUnique_pow_mul_eq_comap_of_isBlowupAlongIdealSheaf (d.map j) (d.center j)
        (d.controlledTransform I m j) m (d.isBlowup j hjd) hle
      have hdivj : Blowup.exceptionalIdeal (d.map j) (d.center j) ^ m * d.controlledTransform I m (j + 1)
          = (d.controlledTransform I m j).comap (d.map j) := d.pow_exceptionalIdeal_mul_controlledTransform_succ I m j ⟨B, hB⟩
      have hcm : t.strictPullbackComparisonMap D (j + 1) hi ≫ d.map j = t.map j ≫ t.strictPullbackComparisonMap D j (le_of_lt hj) :=
        t.strictPullbackComparisonMap_comp_blowupMorphism D j hj
      have hexc : Blowup.exceptionalIdeal (t.map j) (t.center j)
          = (Blowup.exceptionalIdeal (d.map j) (d.center j)).comap (t.strictPullbackComparisonMap D (j + 1) hi) :=
        t.exceptionalIdeal_eq_comap_strictPullbackComparisonMap D j hj
      have key : Blowup.exceptionalIdeal (t.map j) (t.center j) ^ m * t.ideal (j + 1)
          = Blowup.exceptionalIdeal (t.map j) (t.center j) ^ m *
              (d.controlledTransform I m (j + 1)).comap (t.strictPullbackComparisonMap D (j + 1) hi) := by
        calc Blowup.exceptionalIdeal (t.map j) (t.center j) ^ m * t.ideal (j + 1)
            = (t.ideal j).comap (t.map j) := t.ideal_succ j hj
          _ = ((d.controlledTransform I m j).comap (t.strictPullbackComparisonMap D j (le_of_lt hj))).comap (t.map j) := by
              rw [hmj]
          _ = (d.controlledTransform I m j).comap (t.map j ≫ t.strictPullbackComparisonMap D j (le_of_lt hj)) := by
              rw [← Scheme.IdealSheafData.comap_comp]
          _ = (d.controlledTransform I m j).comap (t.strictPullbackComparisonMap D (j + 1) hi ≫ d.map j) := by rw [hcm]
          _ = ((d.controlledTransform I m j).comap (d.map j)).comap (t.strictPullbackComparisonMap D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
          _ = (Blowup.exceptionalIdeal (d.map j) (d.center j) ^ m *
                d.controlledTransform I m (j + 1)).comap (t.strictPullbackComparisonMap D (j + 1) hi) := by rw [hdivj]
          _ = (Blowup.exceptionalIdeal (d.map j) (d.center j) ^ m).comap (t.strictPullbackComparisonMap D (j + 1) hi) *
                (d.controlledTransform I m (j + 1)).comap (t.strictPullbackComparisonMap D (j + 1) hi) :=
              Scheme.IdealSheafData.comap_mul _ _ _
          _ = ((Blowup.exceptionalIdeal (d.map j) (d.center j)).comap (t.strictPullbackComparisonMap D (j + 1) hi)) ^ m *
                (d.controlledTransform I m (j + 1)).comap (t.strictPullbackComparisonMap D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.comap_pow]
          _ = Blowup.exceptionalIdeal (t.map j) (t.center j) ^ m *
                (d.controlledTransform I m (j + 1)).comap (t.strictPullbackComparisonMap D (j + 1) hi) := by rw [hexc]
      exact eq_of_isLocallyGeneratedByNonZeroDivisor_pow_mul_eq_mul
        (isLocallyGeneratedByNonZeroDivisor_exceptionalIdeal (t.isBlowup j hj)) m key
private theorem isMarked_of_strictPullbackBlowupSeq {k : Type u} [Field k] [CharZero k]
    {X X' : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (g : X' ⟶ X)
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : BlowupSequenceData X)
    (t : MarkedBlowupSequenceData (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : StrictPullbackBlowupSeq g t.toMarkedSequenceOfBlowups.toSequenceOfBlowups d.toSequenceOfBlowups)
    (hNd : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hNt : ∀ i ≤ t.length, IsLocallyNoetherian (t.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      MaxContactFunctoriality.IsLocalIsomorphism (D.comp i (t.le_toSequenceOfBlowups_length hi))) :
    d.IsMarked p I m E := by
  have hlen : t.length = d.length := t.length_eq_of_strictPullbackBlowupSeq D
  have hmatch : ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.controlledTransform I m i).comap (t.strictPullbackComparisonMap D i hi) :=
    ideal_eq_comap_controlledTransform t D hNd hcomp
  have hle : ∀ i : ℕ, i < t.length → d.controlledTransform I m i ≤ d.center i ^ m := by
    intro i hi
    exact controlledTransform_le_center_pow t D hcomp i hi (hmatch i (le_of_lt hi))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hid
    have hi : i < t.length := by rw [hlen]; exact hid
    have hid1 : i + 1 ≤ d.length := hid
    have : IsLocallyNoetherian (d.obj (i + 1)) := hNd (i + 1) hid1
    obtain ⟨B, hB, -⟩ := existsUnique_pow_mul_eq_comap_of_isBlowupAlongIdealSheaf (d.map i) (d.center i)
      (d.controlledTransform I m i) m (d.isBlowup i hid) (hle i hi)
    exact ⟨B, hB⟩
  · intro i hid
    have hi : i < t.length := by rw [hlen]; exact hid
    exact support_subset_orderAtLeastLocus_of_le_pow (d.center i) (d.controlledTransform I m i) m (hle i hi)
  · intro i hid
    have hi : i < t.length := by rw [hlen]; exact hid
    have : AlgebraicGeometry.Surjective (t.strictPullbackComparisonMap D i (le_of_lt hi)) :=
      t.surjective_strictPullbackComparisonMap D i (le_of_lt hi)
    refine smooth_subschemeι_comp_of_smooth_comap_comp (t.strictPullbackComparisonMap D i (le_of_lt hi)) (d.projectionToBase i ≫ p) (d.center i)
      (hcomp i (le_of_lt hi)) ?_
    have hc : (d.center i).comap (t.strictPullbackComparisonMap D i (le_of_lt hi)) = t.center i :=
      (t.center_eq_comap_strictPullbackComparisonMap D i hi).symm
    have hpr : t.strictPullbackComparisonMap D i (le_of_lt hi) ≫ d.projectionToBase i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, strictPullbackComparisonMap_comp_projectionToBase t D i (le_of_lt hi), Category.assoc]
    rw [hc, hpr]
    exact t.center_smooth i hi
  · intro i hid
    have hi : i < t.length := by rw [hlen]; exact hid
    have : AlgebraicGeometry.Surjective (t.strictPullbackComparisonMap D i (le_of_lt hi)) :=
      t.surjective_strictPullbackComparisonMap D i (le_of_lt hi)
    refine hasStrictNormalCrossingsWith_of_comap (d.projectionToBase i ≫ p) (t.strictPullbackComparisonMap D i (le_of_lt hi))
      (hcomp i (le_of_lt hi)) (d.center i) (d.boundaryFrom E i) ?_
    have hc : (d.center i).comap (t.strictPullbackComparisonMap D i (le_of_lt hi)) = t.center i :=
      (t.center_eq_comap_strictPullbackComparisonMap D i hi).symm
    have hb : (d.boundaryFrom E i).map (fun A => A.comap (t.strictPullbackComparisonMap D i (le_of_lt hi))) = t.boundary i :=
      (t.boundary_eq_comap_strictPullbackComparisonMap D hNd hNt i (le_of_lt hi)).symm
    have hpr : t.strictPullbackComparisonMap D i (le_of_lt hi) ≫ d.projectionToBase i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, strictPullbackComparisonMap_comp_projectionToBase t D i (le_of_lt hi), Category.assoc]
    rw [hc, hb, hpr]
    exact t.center_snc i hi
end FunctorialResolution.EmbeddedResolution
end

set_option autoImplicit false
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {A B C : Scheme.{u}}
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop)
    (Afam : ℕ → PrincipalizationAssignment.{u}) (T : MarkedIdealWithBoundary.{u})
    (h : MaxContactFunctoriality.OrderReductionHypotheses P T)
    [CharZero T.base]
    [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    [AlgebraicGeometry.Smooth (MaxContactCoverData.coverMap T h.valid)]
    [AlgebraicGeometry.Surjective (MaxContactCoverData.coverMap T h.valid)]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (_hoi : MaxContactFunctoriality.IsLocalIsomorphism (MaxContactCoverData.coverMap T h.valid))
    (_hmult : 1 ≤ MaxContactCoverData.tunedMult T)
    (d : BlowupSequenceData T.scheme)
    (hpb : IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMap T h.valid)
      (MaxContactFunctoriality.coverBlowupSequence hinv Afam T h.valid).toBlowupSequenceData.toSequenceOfBlowups d.toSequenceOfBlowups)
    (hNd : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hNt : ∀ i ≤ (MaxContactFunctoriality.coverBlowupSequence hinv Afam T h.valid).length,
      IsLocallyNoetherian ((MaxContactFunctoriality.coverBlowupSequence hinv Afam T h.valid).obj i))
    (hcomp : ∀ D : StrictPullbackBlowupSeq (MaxContactCoverData.coverMap T h.valid)
        (MaxContactFunctoriality.coverBlowupSequence hinv Afam T h.valid).toMarkedSequenceOfBlowups.toSequenceOfBlowups d.toSequenceOfBlowups,
      ∀ (i : ℕ) (hi : i ≤ (MaxContactFunctoriality.coverBlowupSequence hinv Afam T h.valid).length),
        MaxContactFunctoriality.IsLocalIsomorphism
          (D.comp i ((MaxContactFunctoriality.coverBlowupSequence hinv Afam T h.valid).le_toSequenceOfBlowups_length hi))) :
    d.IsMarked T.structMap (MaxContactCoverData.balancedTunedIdeal T h.valid)
      (MaxContactCoverData.tunedMult T) T.boundary := by
  have : AlgebraicGeometry.Flat (MaxContactCoverData.coverMap T h.valid) := inferInstance
  have D : StrictPullbackBlowupSeq (MaxContactCoverData.coverMap T h.valid)
      (MaxContactFunctoriality.coverBlowupSequence hinv Afam T h.valid).toMarkedSequenceOfBlowups.toSequenceOfBlowups d.toSequenceOfBlowups :=
    hpb.toStrictPullbackBlowupSeq
  exact isMarked_of_strictPullbackBlowupSeq T.structMap (MaxContactCoverData.coverMap T h.valid)
    (MaxContactCoverData.balancedTunedIdeal T h.valid) (MaxContactCoverData.tunedMult T) T.boundary d
    (MaxContactFunctoriality.coverBlowupSequence hinv Afam T h.valid) D hNd hNt (hcomp D)
end FunctorialResolution.EmbeddedResolution
