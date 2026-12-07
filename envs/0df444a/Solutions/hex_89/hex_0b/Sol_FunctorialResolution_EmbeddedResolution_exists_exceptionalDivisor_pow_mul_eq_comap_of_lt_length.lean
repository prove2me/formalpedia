-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.exists_exceptionalDivisor_pow_mul_eq_comap_of_lt_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:54:48.474245+00:00
-- url     : https://prove2.me/submissions/f6e1f8a5-04c8-4404-bb4a-3806bfd39f85

import Mathlib
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_34.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ControlledTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_be.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_PowerContainmentAndOrderLocus
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_63.hex_73.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderAtMultiplicativity
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_a3.hex_28.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_GeometryHypotheses
import Definitions.hex_da.hex_44.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MaxOrder
import Definitions.hex_50.hex_b9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MonomialSplittingFunctoriality
import Definitions.hex_5d.hex_71.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderAlongBlowupSequence
import Definitions.hex_cb.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderReductionAlgorithm
import Definitions.hex_e8.hex_31.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MonomialFactorTransform
import Definitions.hex_3e.hex_b5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CenterInvariant
import Definitions.hex_16.hex_9c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialSplitting
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_48.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IrreducibleComponentsAlongSequence
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_e7.hex_c8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SingleBlowup
import Definitions.hex_3a.hex_f3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceTransforms
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_35.hex_bc.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_ControlledMonomialTransform
import Theorems.hex_be.hex_4d.Thm_FunctorialResolution_EmbeddedResolution_isAdmissible_withIdealAndMult_pow_sup_pow
import Theorems.hex_f9.hex_35.Thm_FunctorialResolution_EmbeddedResolution_isMonomialSplitting_controlledTransform_of_le_length
import Theorems.hex_f8.hex_92.Thm_FunctorialResolution_Blowup_exceptionalIdeal_eq_comap
import Theorems.hex_4f.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_IsAdmissible_withIdealAndMult
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_a5.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_exceptionalDivisor_eq
import Theorems.hex_1d.hex_47.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_projectionToSpec_eq
import Theorems.hex_38.hex_d8.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_smooth_projectionToSpec
import Theorems.hex_52.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_isBlowupAlongIdealSheaf_blowupMorphism
import Theorems.hex_52.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_effectiveCartierSupportContainsNoComponent
import Theorems.hex_c5.hex_ba.Thm_FunctorialResolution_EmbeddedResolution_existsUnique_pow_mul_eq_comap_of_isBlowupAlongIdealSheaf
import Theorems.hex_a1.hex_7f.Thm_FunctorialResolution_EmbeddedResolution_exists_exceptionalIdeal_pow_mul_eq_comap_mul_pow
import Theorems.hex_16.hex_03.Thm_FunctorialResolution_EmbeddedResolution_le_pow_of_hasStrictNormalCrossingsWith
import Theorems.hex_d9.hex_19.Thm_FunctorialResolution_EmbeddedResolution_mem_orderAtLeastLocus_iff
import Theorems.hex_e0.hex_ab.Thm_FunctorialResolution_EmbeddedResolution_natCast_mul_le_mul_iff
import Theorems.hex_0c.hex_74.Thm_FunctorialResolution_EmbeddedResolution_orderAt_pow_sup_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (hG : PrincipalizationGeometryHypotheses.{u}) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissible)
    {M N : T.scheme.IdealSheafData} (hsplit : IsMonomialSplitting T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (hord : ∀ x ∈ orderAtLeastLocus T.ideal T.mult, orderAt N x ≤ (s : ℕ∞))
    (t : MarkedSequenceOfBlowups T.structMap (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (i : ℕ) (hi : i < t.length) :
    (∀ x ∈ (t.center i).support,
        orderAt (MarkedSequenceOfBlowups.controlledNonMonomialTransform t N s i) x = (s : ℕ∞)) ∧
      (↑(t.center i).support : Set ↥(t.schemeAt i)) ⊆
        orderAtLeastLocus (MarkedSequenceOfBlowups.controlledTransform t T.ideal T.mult i) T.mult ∧
      (∃ A : (t.schemeAt (i + 1)).IdealSheafData,
        t.exceptionalDivisor i ^ T.mult * A =
          (MarkedSequenceOfBlowups.controlledTransform t T.ideal T.mult i).comap (t.transitionMapSucc i)) ∧
      (∃ B : (t.schemeAt (i + 1)).IdealSheafData,
        t.exceptionalDivisor i ^ s * B =
          (MarkedSequenceOfBlowups.controlledNonMonomialTransform t N s i).comap (t.transitionMapSucc i)) ∧
      (∃ C : (t.schemeAt (i + 1)).IdealSheafData,
        t.exceptionalDivisor i ^ T.mult * C =
          (MarkedSequenceOfBlowups.controlledMonomialTransform t M T.mult s i).comap (t.transitionMapSucc i) *
            t.exceptionalDivisor i ^ s) := by
  classical
  have hECNC : EffectiveCartierSupportContainsNoComponent.{u} := effectiveCartierSupportContainsNoComponent
  have hadm : (T.withIdealAndMult (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).IsAdmissible :=
    (isAdmissible_withIdealAndMult_pow_sup_pow hT hs hord).1
  have hlevel : ((T.withIdealAndMult (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).transformAt t i).IsAdmissible :=
    MarkedIdealWithBoundary.IsAdmissible.transformAt hECNC hadm t i (le_of_lt hi)
  have hchar : CharZero T.base := hT.charZero
  have hsmooth : AlgebraicGeometry.Smooth (t.projectionToSpec i) :=
    MarkedSequenceOfBlowups.smooth_projectionToSpec hECNC hadm t i (le_of_lt hi)
  have hnoeth : AlgebraicGeometry.IsNoetherian (t.schemeAt (i + 1)) :=
    MarkedSequenceOfBlowups.isNoetherian_schemeAt hECNC hadm t (i + 1) hi
  obtain ⟨hideal_i, hsplit_i, hord_i⟩ :=
    isMonomialSplitting_controlledTransform_of_le_length hG hT hsplit hs hord t i (le_of_lt hi)
  have hexc : t.exceptionalDivisor i = Blowup.exceptionalIdeal (t.transitionMapSucc i) (t.center i) := by
    rw [MarkedSequenceOfBlowups.exceptionalDivisor_eq, Blowup.exceptionalIdeal_eq_comap]
  have hbl : Blowup.IsBlowupAlongIdealSheaf (t.transitionMapSucc i) (t.center i) := t.isBlowupAlongIdealSheaf_blowupMorphism i hi
  have hsncc : HasStrictNormalCrossingsWith (t.projectionToSpec i) (t.center i) (t.boundary i) := by
    rw [MarkedSequenceOfBlowups.projectionToSpec_eq]
    exact t.center_snc i hi
  have hsm : AlgebraicGeometry.Smooth ((t.center i).subschemeι ≫ t.projectionToSpec i) := by
    rw [MarkedSequenceOfBlowups.projectionToSpec_eq]
    exact t.center_smooth i hi
  have key : ∀ x ∈ (t.center i).support,
      orderAt (MarkedSequenceOfBlowups.controlledNonMonomialTransform t N s i) x = (s : ℕ∞) ∧
        (T.mult : ℕ∞) ≤ orderAt (MarkedSequenceOfBlowups.controlledTransform t T.ideal T.mult i) x := by
    intro x hx
    have hx0 : ((T.mult * s : ℕ) : ℕ∞) ≤ orderAt (t.ideal i) x :=
      (mem_orderAtLeastLocus_iff _ _ _).1 (t.center_order i hi hx)
    rw [hideal_i, orderAt_pow_sup_pow T.base (t.projectionToSpec i) _ _ _ _ x, le_min_iff,
      Nat.cast_mul] at hx0
    obtain ⟨h1, h2⟩ := hx0
    have h1' : (s : ℕ∞) ≤ orderAt (MarkedSequenceOfBlowups.controlledNonMonomialTransform t N s i) x :=
      (natCast_mul_le_mul_iff hT.one_le_mult s _).1 h1
    have h2' : (T.mult : ℕ∞) ≤ orderAt (MarkedSequenceOfBlowups.controlledTransform t T.ideal T.mult i) x := by
      refine (natCast_mul_le_mul_iff hs T.mult _).1 ?_
      rwa [mul_comm ((s : ℕ∞)) ((T.mult : ℕ∞))]
    exact ⟨le_antisymm (hord_i x ((mem_orderAtLeastLocus_iff _ _ _).2 h2')) h1', h2'⟩
  have hZP : (↑(t.center i).support : Set ↥(t.schemeAt i)) ⊆
      orderAtLeastLocus (MarkedSequenceOfBlowups.controlledTransform t T.ideal T.mult i) T.mult := by
    intro x hx
    exact (mem_orderAtLeastLocus_iff _ _ _).2 (key x hx).2
  have hZord : (↑(t.center i).support : Set ↥(t.schemeAt i)) ⊆
      orderAtLeastLocus (MarkedSequenceOfBlowups.controlledNonMonomialTransform t N s i) s := by
    intro x hx
    exact (mem_orderAtLeastLocus_iff _ _ _).2 (le_of_eq (key x hx).1.symm)
  have hPle : MarkedSequenceOfBlowups.controlledTransform t T.ideal T.mult i ≤ t.center i ^ T.mult :=
    le_pow_of_hasStrictNormalCrossingsWith (t.projectionToSpec i) (t.center i)
      (MarkedSequenceOfBlowups.controlledTransform t T.ideal T.mult i) (t.boundary i) hsncc T.mult hZP
  have hAle : MarkedSequenceOfBlowups.controlledNonMonomialTransform t N s i ≤ t.center i ^ s :=
    le_pow_of_hasStrictNormalCrossingsWith (t.projectionToSpec i) (t.center i)
      (MarkedSequenceOfBlowups.controlledNonMonomialTransform t N s i) (t.boundary i) hsncc s hZord
  obtain ⟨B', hB', -⟩ := existsUnique_pow_mul_eq_comap_of_isBlowupAlongIdealSheaf (t.transitionMapSucc i) (t.center i)
    (MarkedSequenceOfBlowups.controlledTransform t T.ideal T.mult i) T.mult hbl hPle
  obtain ⟨A', hA', -⟩ := existsUnique_pow_mul_eq_comap_of_isBlowupAlongIdealSheaf (t.transitionMapSucc i) (t.center i)
    (MarkedSequenceOfBlowups.controlledNonMonomialTransform t N s i) s hbl hAle
  obtain ⟨C', hC'⟩ := exists_exceptionalIdeal_pow_mul_eq_comap_mul_pow hG _ hlevel
    (t.center i) hsm hsncc (t.schemeAt (i + 1)) (t.transitionMapSucc i) hbl
    (MarkedSequenceOfBlowups.controlledTransform t T.ideal T.mult i)
    (MarkedSequenceOfBlowups.controlledMonomialTransform t M T.mult s i)
    (MarkedSequenceOfBlowups.controlledNonMonomialTransform t N s i) T.mult s hsplit_i hZP
    (fun x hx => (key x hx).1) B' hB' A' hA'
  refine ⟨fun x hx => (key x hx).1, hZP, ⟨B', ?_⟩, ⟨A', ?_⟩, ⟨C', ?_⟩⟩
  · rw [hexc]
    exact hB'
  · rw [hexc]
    exact hA'
  · rw [hexc]
    exact hC'
end FunctorialResolution.EmbeddedResolution
