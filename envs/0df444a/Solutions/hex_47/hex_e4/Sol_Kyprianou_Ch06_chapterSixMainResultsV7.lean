-- Prove2me | solution 1 for Kyprianou.Ch06.chapterSixMainResultsV7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:49:45.651136+00:00
-- url     : https://prove2.me/submissions/bbd083f4-3ed9-4d45-816d-38719832881f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_e2.hex_f1.Thm_Kyprianou_Ch06_positiveHalfLineRegularityClassification
import Theorems.hex_63.hex_f6.Thm_Kyprianou_Ch06_onlyCompoundPoissonHasClosedNotOpenRegularity
import Theorems.hex_f7.hex_db.Thm_Kyprianou_Ch06_continuousOrMarkedLocalTimeAtMaximumV2
import Theorems.hex_ad.hex_41.Thm_Kyprianou_Ch06_maximumOccupationCoefficientCriterionV2
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_e1.hex_ef.Thm_Kyprianou_Ch06_ascendingLadderSubordinatorDichotomyV3
import Theorems.hex_48.hex_6c.Thm_Kyprianou_Ch06_ascendingLadderTimeDriftV2
import Theorems.hex_35.hex_25.Thm_Kyprianou_Ch06_excursionPointProcessWithPossibleKillingV2
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
import Theorems.hex_44.hex_f8.Thm_Kyprianou_Ch06_exponentialSampledVectorLevyIsInfinitelyDivisible
import Theorems.hex_68.hex_f3.Thm_Kyprianou_Ch06_firstMarkedPoissonPointArrivalAndIndependence
import Theorems.hex_8d.hex_b8.Thm_Kyprianou_Ch06_uniquenessOfAdmissibleWienerHopfFactors
import Theorems.hex_02.hex_77.Thm_Kyprianou_Ch06_stableExamplesOfBoundedVariationZeroDriftRegularityV2
import Theorems.hex_0b.hex_ff.Thm_Kyprianou_Ch06_spectrallyNegativeUnboundedVariationFirstPassageV2
import Theorems.hex_41.hex_08.Thm_Kyprianou_Ch06_exponentialAndGeometricKillingOfCompoundPoissonAgreeV2
import Theorems.hex_0d.hex_26.Thm_Kyprianou_Ch06_compoundPoissonOfBothExtremalOccupations
import Theorems.hex_16.hex_ba.Thm_Kyprianou_Ch06_spectrallyNegativeDescendingLadderHeightTripletV3
import Theorems.hex_c9.hex_fa.Thm_Kyprianou_Ch06_spectrallyNegativeStablePositivityAndSupremumV2
import Theorems.hex_80.hex_5e.Thm_Kyprianou_Ch06_secondWienerHopfFactorisationIdentityV3
import Theorems.hex_c4.hex_2f.Thm_Kyprianou_Ch06_spitzerTwoRegularityCriteria
import Theorems.hex_c0.hex_cb.Thm_Kyprianou_Ch06_geometricTimeRandomWalkWienerHopfFivePartsV2
import Definitions.hex_b8.hex_8f.Def_Kyprianou_Ch06_certificate_result_6_5
import Definitions.hex_58.hex_fc.Def_Kyprianou_Ch06_certificate_result_6_6
import Definitions.hex_fb.hex_52.Def_Kyprianou_Ch06_Result67CertificateV2
import Definitions.hex_00.hex_13.Def_Kyprianou_Ch06_Result68CertificateV2
import Definitions.hex_f2.hex_80.Def_Kyprianou_Ch06_CorrectedCertificatesV4
import Definitions.hex_94.hex_01.Def_Kyprianou_Ch06_Result610CertificateV3
import Definitions.hex_86.hex_98.Def_Kyprianou_Ch06_Result611CertificateV2
import Definitions.hex_75.hex_e5.Def_Kyprianou_Ch06_Result615CertificateV2
import Definitions.hex_8e.hex_a5.Def_Kyprianou_Ch06_Theorem616CertificateV2
import Definitions.hex_9a.hex_8d.Def_Kyprianou_Ch06_certificate_result_6_17
import Definitions.hex_7a.hex_f4.Def_Kyprianou_Ch06_certificate_result_6_18
import Definitions.hex_36.hex_94.Def_Kyprianou_Ch06_certificate_result_6_19
import Definitions.hex_47.hex_1d.Def_Kyprianou_Ch06_certificate_exercise_6_1V2
import Definitions.hex_5e.hex_5e.Def_Kyprianou_Ch06_Exercise62CertificateV2
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch06_Exercise63CertificateV2
import Definitions.hex_4d.hex_d6.Def_Kyprianou_Ch06_certificate_exercise_6_4
import Definitions.hex_27.hex_fb.Def_Kyprianou_Ch06_Exercise66CertificateV2
import Definitions.hex_a0.hex_6e.Def_Kyprianou_Ch06_Exercise67CertificateV3
import Definitions.hex_b8.hex_42.Def_Kyprianou_Ch06_certificate_exercise_6_8
import Definitions.hex_cf.hex_63.Def_Kyprianou_Ch06_Exercise69CertificateV2
set_option autoImplicit false

open Kyprianou.Ch06

/-- Exact 21-milestone conjunction. -/
theorem solution :
  certificate_result_6_5 ∧
  certificate_result_6_6 ∧
  certificate_result_6_7_v2 ∧
  certificate_result_6_8_v2 ∧
  certificate_result_6_9_v2 ∧
  certificate_result_6_10_v3 ∧
  certificate_result_6_11_v2 ∧
  certificate_result_6_15_v2 ∧
  certificate_theorem_6_16_v2 ∧
  certificate_result_6_17 ∧
  certificate_result_6_18 ∧
  certificate_result_6_19 ∧
  certificate_exercise_6_1V2 ∧
  certificate_exercise_6_2_v2 ∧
  certificate_exercise_6_3_v2 ∧
  certificate_exercise_6_4 ∧
  certificate_exercise_6_5_v3 ∧
  certificate_exercise_6_6_v2 ∧
  certificate_exercise_6_7_v3 ∧
  certificate_exercise_6_8 ∧
  certificate_exercise_6_9_v2 := by
  exact ⟨Kyprianou.Ch06.positiveHalfLineRegularityClassification,
    Kyprianou.Ch06.onlyCompoundPoissonHasClosedNotOpenRegularity,
    Kyprianou.Ch06.continuousOrMarkedLocalTimeAtMaximumV2,
    Kyprianou.Ch06.maximumOccupationCoefficientCriterionV2,
    Kyprianou.Ch06.inverseLocalTimeStoppingTimesComplete,
    Kyprianou.Ch06.ascendingLadderSubordinatorDichotomyV3,
    Kyprianou.Ch06.ascendingLadderTimeDriftV2,
    Kyprianou.Ch06.excursionPointProcessWithPossibleKillingV2,
    Kyprianou.Ch06.wienerHopfFactorisationAllFourPartsV2,
    Kyprianou.Ch06.exponentialSampledVectorLevyIsInfinitelyDivisible,
    Kyprianou.Ch06.firstMarkedPoissonPointArrivalAndIndependence,
    Kyprianou.Ch06.uniquenessOfAdmissibleWienerHopfFactors,
    Kyprianou.Ch06.stableExamplesOfBoundedVariationZeroDriftRegularityV2,
    Kyprianou.Ch06.spectrallyNegativeUnboundedVariationFirstPassageV2,
    Kyprianou.Ch06.exponentialAndGeometricKillingOfCompoundPoissonAgreeV2,
    Kyprianou.Ch06.compoundPoissonOfBothExtremalOccupations,
    Kyprianou.Ch06.spectrallyNegativeDescendingLadderHeightTripletV3,
    Kyprianou.Ch06.spectrallyNegativeStablePositivityAndSupremumV2,
    Kyprianou.Ch06.secondWienerHopfFactorisationIdentityV3,
    Kyprianou.Ch06.spitzerTwoRegularityCriteria,
    Kyprianou.Ch06.geometricTimeRandomWalkWienerHopfFivePartsV2⟩
