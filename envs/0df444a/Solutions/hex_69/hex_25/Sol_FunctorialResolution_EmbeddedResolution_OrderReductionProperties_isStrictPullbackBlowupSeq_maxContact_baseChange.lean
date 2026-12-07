-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.OrderReductionProperties.isStrictPullbackBlowupSeq_maxContact_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:46:14.953686+00:00
-- url     : https://prove2.me/submissions/41977339-b4c6-49fb-974f-19d4ee44c75e

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_55.hex_ea.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsWithoutUnitIdeals
import Definitions.hex_36.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsSmoothBaseChange
import Definitions.hex_6c.hex_35.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothDivisorEtaleChart
import Definitions.hex_7f.hex_a0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafFieldBaseChange
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_46.hex_0c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafSmoothPullback
import Definitions.hex_ec.hex_9c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_FieldBaseChangeAdmissible
import Definitions.hex_25.hex_fd.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IsoBlowupRemovalBaseChange
import Definitions.hex_32.hex_1d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IsoBlowupRemoval
import Definitions.hex_a3.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceComposition
import Definitions.hex_7c.hex_aa.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_SmoothPullbackAdmissible
import Definitions.hex_2a.hex_db.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_StrictPullbackCriterion
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_0f.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_DisjointUnionOfOpens
import Definitions.hex_02.hex_71.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_VanishingIdealHypotheses
import Definitions.hex_f1.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactHypersurface
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_1b.hex_20.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactEtaleUniqueness
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_bc.hex_a3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheafMultiplicativity
import Definitions.hex_c0.hex_2d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedIdeal
import Definitions.hex_6d.hex_70.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheafBlowupSequence
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_0d.hex_95.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CertificateOpenRestriction
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_ce.hex_c1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_KrullDimEtaleBaseChange
import Definitions.hex_50.hex_72.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FiniteKrullDim
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_ee.hex_f9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CanonicalPrincipalization
import Definitions.hex_3e.hex_b5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CenterInvariant
import Definitions.hex_eb.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialNearPoint
import Definitions.hex_ad.hex_15.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_BoundaryRelabeling
import Definitions.hex_29.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactHypersurfaceFieldBaseChange
import Definitions.hex_1a.hex_04.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_SmoothDivisorSmoothPullback
import Definitions.hex_8f.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_TunedMarkedBlowupSeq
import Definitions.hex_6e.hex_fa.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_LowerDimReductionFieldBaseChange
import Definitions.hex_53.hex_24.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_OrderCertificateDescent
import Definitions.hex_6e.hex_4c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactGeometryHypotheses
import Definitions.hex_b0.hex_4f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactGeometry
import Definitions.hex_1d.hex_f0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_CoverDescent
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_65.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BoundarySeparation
import Definitions.hex_74.hex_0b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactResolution
import Definitions.hex_53.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_CoverTriple
import Definitions.hex_6c.hex_c6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DescentHypotheses
import Definitions.hex_b7.hex_9f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MultiplicityOneCover
import Definitions.hex_cd.hex_68.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactOrderReduction
import Definitions.hex_d9.hex_b1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DerivedAndCoverTriples
import Definitions.hex_58.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_EmptyOrderLocusAfterReduction
import Definitions.hex_ff.hex_b0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_OrderReductionFieldBaseChange
import Definitions.hex_c1.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_FaithfullyFlatDescent
import Definitions.hex_04.hex_34.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_RemoveUnitIdeals
import Definitions.hex_7f.hex_aa.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_EmptyOrderLocusPullback
import Definitions.hex_9f.hex_04.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactCover
import Definitions.hex_c9.hex_3a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_EtalePullbackOfMaxContact
import Definitions.hex_03.hex_51.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactCoverDescent
import Definitions.hex_cd.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_SmoothPullbackMaxContactCover
import Definitions.hex_7c.hex_9a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactCoverProperties
import Definitions.hex_aa.hex_df.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BoundarySeparationBaseChange
import Definitions.hex_9c.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_OrderCertificatesMultiplicityOne
import Definitions.hex_01.hex_9c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_HypersurfaceReductionFunctoriality
import Definitions.hex_aa.hex_f4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_SeparateBoundaryFieldBaseChange
import Definitions.hex_53.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_SameNontrivialBoundary
import Definitions.hex_b7.hex_af.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_LevelwiseIso
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_4c.hex_d1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IsoInvariance
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_35.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SupportsAlongSequence
import Definitions.hex_a8.hex_3f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_DimensionNonincreasing
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_5c.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_OrderReductionCompatibility
import Theorems.hex_34.hex_f4.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionProperties_tunedSheafProperties
import Theorems.hex_b4.hex_90.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionProperties_validBaseChange
import Theorems.hex_73.hex_cb.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionProperties_orderAtBaseChangeEq
import Theorems.hex_7e.hex_ad.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionProperties_derivIdealSheafIterate_comm_baseChange
import Theorems.hex_cb.hex_55.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionProperties_forall_isAdmissible_dropTrivialBoundary
import Theorems.hex_4b.hex_c6.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionProperties_forall_isMarked_of_isMarked_dropTrivialBoundary
import Theorems.hex_73.hex_56.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionProperties_maxContactHypersurfaceSmoothPullback
import Theorems.hex_81.hex_22.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionProperties_isMaxContactInvariantBalancedTuned_of_tunedSheafProperties
import Theorems.hex_f8.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionProperties_orderReductionHypotheses
import Theorems.hex_d1.hex_10.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionProperties_maxContactCoverProperties
import Theorems.hex_50.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionProperties_isBaseChangeInherited
import Theorems.hex_10.hex_b4.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionProperties_coverSequenceProperties_of_isBoundaryDivisorReduction
import Theorems.hex_8d.hex_da.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionProperties_markingDescends
import Theorems.hex_53.hex_9d.Thm_FunctorialResolution_EmbeddedResolution_IsStrictPullbackBlowupSeq_of_length_zero
import Theorems.hex_03.hex_cf.Thm_FunctorialResolution_EmbeddedResolution_LowerDimReductionPullback_length_eq_zero_of_orderAtLeastLocus_eq_empty
import Theorems.hex_d4.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_IsAdmissible_isNoetherian
import Theorems.hex_cb.hex_aa.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_IsAdmissible_topologicalKrullDim_lt_top
import Theorems.hex_13.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_dim_baseChange
import Theorems.hex_50.hex_96.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_isAdmissible_baseChange
import Theorems.hex_be.hex_81.Thm_FunctorialResolution_EmbeddedResolution_MaxContactFunctoriality_coverMap_flat
import Theorems.hex_9b.hex_7c.Thm_FunctorialResolution_EmbeddedResolution_MaxContactFunctoriality_coverMap_surjective
import Theorems.hex_43.hex_1c.Thm_FunctorialResolution_EmbeddedResolution_MaxContactFunctoriality_length_eq_zero_of_orderAtLeastLocus_eq_empty
import Theorems.hex_b1.hex_35.Thm_FunctorialResolution_EmbeddedResolution_MaxContactOpenCover_krullDimSucc_coverTriple_scheme_le_dim
import Theorems.hex_e2.hex_52.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_dim
import Theorems.hex_aa.hex_dd.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionFieldBaseChange_dropTrivialBoundary_withBoundary_baseChange
import Theorems.hex_9a.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionFieldBaseChange_isStrictPullbackBlowupSeq_baseChange_withBoundary
import Theorems.hex_7d.hex_42.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionFieldBaseChange_maxContactHypersurfaceBaseChange
import Theorems.hex_c1.hex_83.Thm_FunctorialResolution_EmbeddedResolution_OrderReductionFieldBaseChange_surjective_baseChange_fst
import Theorems.hex_26.hex_68.Thm_FunctorialResolution_EmbeddedResolution_krullDimSucc_le_of_etale
import Theorems.hex_d1.hex_ab.Thm_FunctorialResolution_EmbeddedResolution_orderAtLeastLocus_comap_fieldBaseChange
import Theorems.hex_79.hex_45.Thm_FunctorialResolution_EmbeddedResolution_orderAt_comap_fieldBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_dim


section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace FunctorialResolution.EmbeddedResolution.OrderReductionProperties
private theorem coverFaithfullyFlat (P : ℕ → Prop) :
    MaxContactFunctoriality.CoverFaithfullyFlat.{u} P := by
  intro T h
  exact ⟨MaxContactFunctoriality.coverMap_surjective tunedSheafProperties.{u} T h,
    MaxContactFunctoriality.coverMap_flat T h⟩
private theorem pullback_snd_of_isStableUnderBaseChange
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hf : P f) :
    P (pullback.snd f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g) hf
private theorem pullback_fst_of_isStableUnderBaseChange
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hg : P g) :
    P (pullback.fst f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g).flip hg
end FunctorialResolution.EmbeddedResolution.OrderReductionProperties
end

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open FunctorialResolution FunctorialResolution.EmbeddedResolution FunctorialResolution.EmbeddedResolution.OrderReductionProperties
namespace FunctorialResolution.EmbeddedResolution.OrderReductionProperties
theorem _root_.solution
    (hinv : ComapIsoInvariance.{u}) (n : ℕ) (A : ℕ → PrincipalizationAssignment.{u})
    (L : PrincipalizationAssignment.{u})
    (hdiv : ∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissible) (hP : T.krullDimSucc ≤ n)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange K f).scheme.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChange K f).boundary E')
    (hV' : ((T.baseChange K f).withBoundary E').IsAdmissible)
    (hP' : ((T.baseChange K f).withBoundary E').krullDimSucc ≤ n) :
    IsStrictPullbackBlowupSeq (pullback.fst T.structMap (specMapOfFieldHom T.base K f))
      (MaxContactFunctoriality.maxContactPrincipalization hinv A
        ((T.baseChange K f).withBoundary E')).toSequenceOfBlowups
      (MaxContactFunctoriality.maxContactPrincipalization hinv A T).toSequenceOfBlowups := by
  have hcz : CharZero T.base := f.charZero
  have hsm : AlgebraicGeometry.Smooth T.structMap := by
    cases hV
    assumption
  have hflat0 : AlgebraicGeometry.Flat (specMapOfFieldHom T.base K f) := inferInstance
  have hflat : AlgebraicGeometry.Flat
      (pullback.fst T.structMap (specMapOfFieldHom T.base K f)) :=
    pullback_fst_of_isStableUnderBaseChange (P := @AlgebraicGeometry.Flat.{u}) _ _ hflat0
  have hordS : ∀ x : ↥((T.baseChange K f).withBoundary E').scheme,
      orderAt ((T.baseChange K f).withBoundary E').ideal x
        = orderAt T.ideal ((pullback.fst T.structMap (specMapOfFieldHom T.base K f)) x) :=
    FunctorialResolution.EmbeddedResolution.orderAt_comap_fieldBaseChange T.structMap (CommRingCat.ofHom f) T.ideal
  have hcsS : orderAtLeastLocus ((T.baseChange K f).withBoundary E').ideal
      ((T.baseChange K f).withBoundary E').mult
      = (pullback.fst T.structMap (specMapOfFieldHom T.base K f)) ⁻¹' orderAtLeastLocus T.ideal T.mult :=
    FunctorialResolution.EmbeddedResolution.orderAtLeastLocus_comap_fieldBaseChange T.structMap (CommRingCat.ofHom f) T.ideal T.mult
  have hordBound : ∀ x : ↥((T.baseChange K f).withBoundary E').scheme,
      orderAt ((T.baseChange K f).withBoundary E').ideal x
        ≤ ((((T.baseChange K f).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [hordS x]
    exact hO _
  by_cases hemp : orderAtLeastLocus T.ideal T.mult = ∅
  · have hempS : orderAtLeastLocus ((T.baseChange K f).withBoundary E').ideal
        ((T.baseChange K f).withBoundary E').mult = ∅ := by
      rw [hcsS, hemp]
      exact Set.preimage_empty
    refine FunctorialResolution.EmbeddedResolution.IsStrictPullbackBlowupSeq.of_length_zero _ _ _ ?_ ?_
    · exact FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A
        ((T.baseChange K f).withBoundary E') hV' hP' hordBound hempS
    · exact FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have hne : (orderAtLeastLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n) T := ⟨hP, hO, hne, hV⟩
    have hneS : (orderAtLeastLocus ((T.baseChange K f).withBoundary E').ideal
        ((T.baseChange K f).withBoundary E').mult).Nonempty := by
      rw [hcsS]
      exact Set.Nonempty.preimage hne
        (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.surjective_baseChange_fst T K f).1
    have hypS : MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n)
        ((T.baseChange K f).withBoundary E') := ⟨hP', hordBound, hneS, hV'⟩
    have htrimv : (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).IsAdmissible := forall_isAdmissible_dropTrivialBoundary.{u} T hV
    have hyptrim : MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n) (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) :=
      hyp.of_dropTrivialBoundaryAdmissible forall_isAdmissible_dropTrivialBoundary.{u}
    have htrEq : FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary ((T.baseChange K f).withBoundary E')
        = (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
            (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f) :=
      FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundary_withBoundary_baseChange T K f E' hE
    have hypA : MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n)
        ((FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
          (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) := by
      rw [← htrEq]
      exact hypS.of_dropTrivialBoundaryAdmissible forall_isAdmissible_dropTrivialBoundary.{u}
    have hA'v : ((FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
        (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)).IsAdmissible := hypA.valid
    have hDv : (FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple
        ((FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
          (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hA'v).IsAdmissible :=
      FunctorialResolution.EmbeddedResolution.BoundarySeparationByMaxContact.isAdmissible_coverTriple maxContactCoverProperties (fun d => d ≤ n) _ hypA
    have hcoverAdm : (FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T)
        htrimv).IsAdmissible :=
      FunctorialResolution.EmbeddedResolution.BoundarySeparationByMaxContact.isAdmissible_coverTriple maxContactCoverProperties (fun d => d ≤ n) _ hyptrim
    have hCbcv : ((FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T)
        htrimv).baseChange K
          (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))).IsAdmissible :=
      MarkedIdealWithBoundary.isAdmissible_baseChange _ hcoverAdm K
        (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
          (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))
    have hnD : AlgebraicGeometry.IsNoetherian
        (FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple
          ((FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
            (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hA'v).scheme := hDv.isNoetherian
    have hnC : AlgebraicGeometry.IsNoetherian
        ((FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv).baseChange K
          (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))).scheme := hCbcv.isNoetherian
    have hqcCover : AlgebraicGeometry.QuasiCompact
        (FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverMap
          ((FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
            (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hA'v) := by
      constructor
      intro U hU hU2
      have hns : TopologicalSpace.NoetherianSpace
          ↥(FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple
            ((FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
              (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hA'v).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have hqcCbc : AlgebraicGeometry.QuasiCompact
        ((FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv).baseChange K
          (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))).structMap := by
      constructor
      intro U hU hU2
      have hns : TopologicalSpace.NoetherianSpace
          ↥((FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T)
              htrimv).baseChange K
            (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
              (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have hqcSnd : AlgebraicGeometry.QuasiCompact
        (pullback.snd
          (FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverMap
            ((FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
              (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hA'v)
          (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.coverBaseChangeMap (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))) :=
      pullback_snd_of_isStableUnderBaseChange (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
        hqcCover
    have hetSnd : AlgebraicGeometry.Etale
        (pullback.snd
          (FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverMap
            ((FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
              (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hA'v)
          (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.coverBaseChangeMap (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))) :=
      pullback_snd_of_isStableUnderBaseChange (P := @AlgebraicGeometry.Etale.{u}) _ _
        inferInstance
    have hdimChart : ((FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T)
        htrimv).baseChange K
          (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))).krullDimSucc ≤ (T.baseChange K f).krullDimSucc := by
      rw [MarkedIdealWithBoundary.dim_baseChange _ hcoverAdm, MarkedIdealWithBoundary.dim_baseChange T hV]
      have h1 := FunctorialResolution.EmbeddedResolution.MaxContactOpenCover.krullDimSucc_coverTriple_scheme_le_dim (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv
      rw [FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_dim] at h1
      exact h1
    have hdimQ := FunctorialResolution.EmbeddedResolution.krullDimSucc_le_of_etale
      (pullback.snd
        (FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverMap
          ((FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
            (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hA'v)
        (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.coverBaseChangeMap (FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
          (FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)))
      hCbcv.topologicalKrullDim_lt_top
    exact FunctorialResolution.EmbeddedResolution.OrderReductionFieldBaseChange.isStrictPullbackBlowupSeq_baseChange_withBoundary
      maxContactCoverProperties orderReductionHypotheses (isMaxContactInvariantBalancedTuned_of_tunedSheafProperties tunedSheafProperties.{u})
      maxContactHypersurfaceSmoothPullback.{u} derivIdealSheafIterate_comm_baseChange.{u} validBaseChange.{u} orderAtBaseChangeEq.{u}
      EmbeddedResolution.OrderReductionFieldBaseChange.maxContactHypersurfaceBaseChange.{u} hinv (fun d => d ≤ n)
      (fun _ _ hab hb => le_trans hab hb) A L hdiv (isBaseChangeInherited (fun d => d ≤ n))
      (coverSequenceProperties_of_isBoundaryDivisorReduction hinv n A L hdiv) (markingDescends hinv (fun d => d ≤ n) A)
      (coverFaithfullyFlat (fun d => d ≤ n)) forall_isAdmissible_dropTrivialBoundary.{u} forall_isMarked_of_isMarked_dropTrivialBoundary.{u}
      T hV hP hO K f E' hE hV' hP' hdimChart
      (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ hqcSnd hqcCbc)
      (le_trans hdimQ hdimChart)
end FunctorialResolution.EmbeddedResolution.OrderReductionProperties
