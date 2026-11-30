-- Prove2me | solution 1 for Kyprianou.Ch05.chapterFiveMainResultsV3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:14:00.883736+00:00
-- url     : https://prove2.me/submissions/007bc97a-910d-4dcb-b422-08eacfc26857

import Definitions.hex_86.hex_54.Def_Kyprianou_Ch05_ChapterCertificateGroupA
import Definitions.hex_6d.hex_6e.Def_Kyprianou_Ch05_ChapterCertificateGroupB
import Definitions.hex_4c.hex_1d.Def_Kyprianou_Ch05_ChapterCertificateGroupC
import Definitions.hex_49.hex_61.Def_Kyprianou_Ch05_ChapterCertificateGroupD
import Definitions.hex_80.hex_33.Def_Kyprianou_Ch05_ChapterCertificateGroupE
import Definitions.hex_ea.hex_26.Def_Kyprianou_Ch05_ChapterCertificateCorrectionsV2
import Theorems.hex_d5.hex_45.Thm_Kyprianou_Ch05_classicalRenewalTheoremV2
import Theorems.hex_23.hex_6f.Thm_Kyprianou_Ch05_potentialRenewalIdentity
import Theorems.hex_fc.hex_b2.Thm_Kyprianou_Ch05_subordinatorPotentialRenewalLimits
import Theorems.hex_93.hex_1e.Thm_Kyprianou_Ch05_killedSubordinatorPotentialLattice
import Theorems.hex_c6.hex_c3.Thm_Kyprianou_Ch05_renewalJointOvershootUndershoot
import Theorems.hex_fc.hex_56.Thm_Kyprianou_Ch05_killedJointPassageKernel
import Theorems.hex_b9.hex_5f.Thm_Kyprianou_Ch05_finiteMeanPassageJointWeakLimit
import Theorems.hex_06.hex_23.Thm_Kyprianou_Ch05_noLandingByJumpInfiniteActivity
import Theorems.hex_33.hex_56.Thm_Kyprianou_Ch05_creepingEquivalenceDensity
import Theorems.hex_e5.hex_94.Thm_Kyprianou_Ch05_creepingProbabilityBounds
import Theorems.hex_1d.hex_8d.Thm_Kyprianou_Ch05_creepingProbabilityContinuous
import Theorems.hex_2f.hex_cd.Thm_Kyprianou_Ch05_karamataTauberianInfinity
import Theorems.hex_5a.hex_5b.Thm_Kyprianou_Ch05_karamataMonotoneDensityInfinityV2
import Theorems.hex_78.hex_04.Thm_Kyprianou_Ch05_karamataTauberianZeroV2
import Theorems.hex_7f.hex_a1.Thm_Kyprianou_Ch05_dynkinLampertiJointWeakLimit
import Theorems.hex_b5.hex_53.Thm_Kyprianou_Ch05_regularVariationPotentialAndTailLimits
import Theorems.hex_66.hex_d1.Thm_Kyprianou_Ch05_exercise51ProveTheorem57
import Theorems.hex_a9.hex_ad.Thm_Kyprianou_Ch05_exercise52SpectrallyPositiveRiskJointLawV2
import Theorems.hex_54.hex_a1.Thm_Kyprianou_Ch05_exercise53SizeBiasedUniformRepresentation
import Theorems.hex_76.hex_01.Thm_Kyprianou_Ch05_exercise54CorrelatedBivariateQuadrupleLawV2
import Theorems.hex_cb.hex_0a.Thm_Kyprianou_Ch05_exercise55ExponentialPassageAllParts
import Theorems.hex_ef.hex_de.Thm_Kyprianou_Ch05_exercise56StableSubordinatorAllParts
import Theorems.hex_56.hex_70.Thm_Kyprianou_Ch05_exercise57TransformsAndConverseAllParts
import Theorems.hex_87.hex_cb.Thm_Kyprianou_Ch05_exercise58KilledTailRatioAllParts
import Theorems.hex_0d.hex_88.Thm_Kyprianou_Ch05_exercise59ZeroDriftPolarPoints
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory Filter
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

/-- Complete chapter certificate requiring every numbered result and exercise. -/
theorem solution :
    (∀ (F : Measure Real) [IsProbabilityMeasure F]
    (hSupport : F (Set.Iio (0 : Real)) = 0)
    (hFiniteMean : Integrable (fun x : Real => x) F)
    (hPositiveMean : 0 < ∫ x : Real, x ∂F),
    let mu := ∫ x : Real, x ∂F;
        let V := renewalMeasure F;
        ((NonLatticeMeasure F →
          ∀ y : Real, 0 < y →
            Tendsto
              (fun x : Real => (V (Set.Ioc x (x + y))).toReal)
              atTop (nhds (y / mu))) ∧
         (NonLatticeMeasure F →
          ∀ h : Real → Real, Measurable h → DirectlyRiemannIntegrable h →
            Tendsto
              (fun x : Real =>
                ∫ z in Set.Icc (0 : Real) x, h (x - z) ∂V)
              atTop
              (nhds ((∫ z in Set.Ici (0 : Real), h z ∂volume) / mu))) ∧
         (Tendsto
           (fun x : Real => (V (Set.Icc (0 : Real) x)).toReal / x)
           atTop (nhds (1 / mu))))) ∧
    certificate_5_2 ∧
    certificate_5_3 ∧
    certificate_5_4 ∧
    certificate_5_5 ∧
    certificate_5_6 ∧
    certificate_5_7 ∧
    certificate_5_8 ∧
    certificate_5_9 ∧
    certificate_5_10 ∧
    certificate_5_11 ∧
    certificate_5_13 ∧
    certificate_5_14V2 ∧
    certificate_5_15V2 ∧
    certificate_5_16 ∧
    certificate_5_17 ∧
    certificate_exercise_5_1 ∧
    certificate_exercise_5_2V2 ∧
    certificate_exercise_5_3 ∧
    certificate_exercise_5_4V2 ∧
    certificate_exercise_5_5 ∧
    certificate_exercise_5_6 ∧
    certificate_exercise_5_7 ∧
    certificate_exercise_5_8 ∧
    certificate_exercise_5_9 := by
  exact ⟨
    Kyprianou.Ch05.classicalRenewalTheoremV2,
    Kyprianou.Ch05.potentialRenewalIdentity,
    Kyprianou.Ch05.subordinatorPotentialRenewalLimits,
    Kyprianou.Ch05.killedSubordinatorPotentialLattice,
    Kyprianou.Ch05.renewalJointOvershootUndershoot,
    Kyprianou.Ch05.killedJointPassageKernel,
    Kyprianou.Ch05.finiteMeanPassageJointWeakLimit,
    Kyprianou.Ch05.noLandingByJumpInfiniteActivity,
    Kyprianou.Ch05.creepingEquivalenceDensity,
    Kyprianou.Ch05.creepingProbabilityBounds,
    Kyprianou.Ch05.creepingProbabilityContinuous,
    Kyprianou.Ch05.karamataTauberianInfinity,
    Kyprianou.Ch05.karamataMonotoneDensityInfinityV2,
    Kyprianou.Ch05.karamataTauberianZeroV2,
    Kyprianou.Ch05.dynkinLampertiJointWeakLimit,
    Kyprianou.Ch05.regularVariationPotentialAndTailLimits,
    Kyprianou.Ch05.exercise51ProveTheorem57,
    Kyprianou.Ch05.exercise52SpectrallyPositiveRiskJointLawV2,
    Kyprianou.Ch05.exercise53SizeBiasedUniformRepresentation,
    Kyprianou.Ch05.exercise54CorrelatedBivariateQuadrupleLawV2,
    Kyprianou.Ch05.exercise55ExponentialPassageAllParts,
    Kyprianou.Ch05.exercise56StableSubordinatorAllParts,
    Kyprianou.Ch05.exercise57TransformsAndConverseAllParts,
    Kyprianou.Ch05.exercise58KilledTailRatioAllParts,
    Kyprianou.Ch05.exercise59ZeroDriftPolarPoints
  ⟩


