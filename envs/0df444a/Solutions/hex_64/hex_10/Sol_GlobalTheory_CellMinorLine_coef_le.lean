-- Prove2me | solution 1 for GlobalTheory.CellMinorLine.coef_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:47:30.619285+00:00
-- url     : https://prove2.me/submissions/62d59f7a-b910-472d-ab2e-01e385c88cab

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_c5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentEstimate
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupBesselGrowth
import Definitions.hex_87.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsCoordLeOfLOneNormLe
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_0d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorDecompositionInjectiveParameters
import Definitions.hex_7f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PieriTensorDecomposition
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRep
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LenEqOfUnitriangular
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_9c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureAeMemAndMeasurableBesselModel
import Definitions.hex_04.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselPeriodPositivityStatement
import Definitions.hex_aa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusNormaliserBessel
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockProjectionBesselStatement
import Definitions.hex_15.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRepStatement
import Definitions.hex_5c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMapPairingBoundStatement
import Definitions.hex_5a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacter
import Definitions.hex_40.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusCommutesWithUnipotentStatement
import Definitions.hex_4b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MomentPieriNumericsOfSizeHypsStatement
import Definitions.hex_2a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeProportional
import Definitions.hex_10.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DegreeNearParameterBoundStatement
import Definitions.hex_7d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeSizeConsequencesOfWordIndependentHyps
import Definitions.hex_51.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassBoundLowTypesAltBis
import Definitions.hex_bc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairingEqLeadingMinor
import Definitions.hex_54.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagWedgeFixedAndLengthEqProdDistancesStatement
import Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstNormAddSubsetIndicatorLe
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellMinorLine
open GlobalTheory.BesselMove
variable {k r q0 : ℕ}
namespace GlobalTheory.CellMinorLine
theorem _root_.solution {a x y d e s p p' N : ℝ} (hd : 0 < d) (he : 0 < e) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a ≤ Real.sqrt (d / e) * (x * y)) (h1 : x ^ 2 * d / e ≤ s ^ 2 * p) (h2 : y ^ 2 * d / e ≤ s ^ 2 * p')
    (h3 : e ≤ N * d) (hp : 1 ≤ p) (hp' : 1 ≤ p') (hN : 1 ≤ N) : a ≤ s ^ 2 * p * p' * N := by
  refine ha.trans ((pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_)
  have h4 : e / d ≤ N := by rwa [div_le_iff₀ hd]
  have h5 : 1 ≤ p * p' * N := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp hp') hN
  calc (Real.sqrt (d / e) * (x * y)) ^ 2 = (x ^ 2 * d / e) * (y ^ 2 * d / e) * (e / d) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
    _ ≤ (s ^ 2 * p) * (s ^ 2 * p') * N := by gcongr
    _ = (s ^ 2) ^ 2 * (p * p' * N) * 1 := by ring
    _ ≤ (s ^ 2) ^ 2 * (p * p' * N) * (p * p' * N) := by gcongr
    _ = _ := by ring
end GlobalTheory.CellMinorLine
