-- Prove2me | solution 1 for GlobalTheory.NormExact.exists_stdFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:41:23.070506+00:00
-- url     : https://prove2.me/submissions/2f51967f-5c82-4c47-a409-2ab58de7723a

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVectorIsThetaFunctionDefinitePairStatement
import Definitions.hex_3e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRealFixesFockMaximalMinorsStatement
import Definitions.hex_1b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPointsMixMaximalMinorFockVectorsUnitaryStatement
import Definitions.hex_73.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemL2OfContinuousAutomorphicStatement
import Definitions.hex_0c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDefiniteUnitaryQuotientEqClassSumStatement
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_ce.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqZeroOfReal
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresenta
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFacts
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_57.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStandardPositiveDefiniteHermitianSpaceRankStatement
import Definitions.hex_b4.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicEmbeddingStandardUnitaryGroupStatement
import Definitions.hex_58.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCompactLevelOfStandardCongruenceLevelStatement
import Definitions.hex_c6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVolumeOneMeasureDefiniteOpenCompactStatement
import Definitions.hex_31.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMeasureEqRelIndexSmulStatement
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormScaleCurveIdealStatement
import Definitions.hex_7c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfThetaModelCharacterStatement
import Definitions.hex_dc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasInfinityExponentOfFinitePartPowerStatement
import Definitions.hex_9d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicThetaReadsCurveThetaFunctionStatement
import Definitions.hex_7c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockVacuumOfReadsGaussianEntireStatement
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFinitePointReadsClassicalTranslationStatement
import Definitions.hex_4a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVectorMinorProductOriginEqPeriodsJetStatement
import Definitions.hex_e4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedThetaFunctionsReadOfMovedVacuumReadsStatement
import Definitions.hex_7d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFinitePartMovesVacuumAsThetaModelStatement
import Definitions.hex_77.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCongLevelOfIsBlockLevel
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_4f.hex_8a.Thm_Formalism_L2_SG_Pf_Tau_t0
import Theorems.hex_cb.hex_ae.Thm_GlobalTheory_EX_HostVal_J_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_3e.hex_b1.Thm_GlobalTheory_NormExact_isCongLevel_intG
import Theorems.hex_d1.hex_6a.Thm_GlobalTheory_T_exists_finiteAdelicEmbedding_standardUnitaryGroup
import Theorems.hex_2d.hex_6c.Thm_GlobalTheory_T_exists_openCompactLevel_of_standardCongruenceLevel
import Theorems.hex_19.hex_0d.Thm_GlobalTheory_T_exists_standardPositiveDefinite_hermitianSpace_rank
import Theorems.hex_61.hex_c2.Thm_GlobalTheory_T_exists_volumeOne_measure_definite_openCompact
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.NormExact
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ} {P : Pair D cc δ t0 Q} {X : Data P} {r : D.host.E}
namespace GlobalTheory.NormExact
theorem _root_.solution (P : Pair D cc δ t0 Q) (hJ : IsCongLevel P.J) :
    ∃ (Y : Frame P) (K₀ : Subgroup (GL (Fin Y.B.rank) (Lev.EAf D))) (μ₀ : Measure (GA D Y.B)),
      IsStdFrame P Y ∧ IsMaxLevel Y K₀ μ₀ := by
  obtain ⟨A, rA, gA, dA⟩ := GlobalTheory.T.exists_standardPositiveDefinite_hermitianSpace_rank D P.a
  obtain ⟨B, rB, gB, dB⟩ := GlobalTheory.T.exists_standardPositiveDefinite_hermitianSpace_rank D P.d
  obtain ⟨ιA, pA, iA, sA, qA⟩ := GlobalTheory.T.exists_finiteAdelicEmbedding_standardUnitaryGroup A P.a gA rA
  obtain ⟨ιB, pB, iB, sB, qB⟩ := GlobalTheory.T.exists_finiteAdelicEmbedding_standardUnitaryGroup B P.d gB rB
  obtain ⟨KA, lA, mA⟩ := GlobalTheory.T.exists_openCompactLevel_of_standardCongruenceLevel A P.a ιA _ gA pA iA sA le_rfl (isCongLevel_intG _)
  obtain ⟨KB, lB, mB⟩ := GlobalTheory.T.exists_openCompactLevel_of_standardCongruenceLevel B P.d ιB _ gB pB iB sB P.J_le hJ
  obtain ⟨K₀, l₀, m₀⟩ := GlobalTheory.T.exists_openCompactLevel_of_standardCongruenceLevel B P.d ιB _ gB pB iB sB le_rfl (isCongLevel_intG _)
  obtain ⟨μA, 𝓕A, hA⟩ := GlobalTheory.T.exists_volumeOne_measure_definite_openCompact A KA dA lA
  obtain ⟨μB, 𝓕B, hB⟩ := GlobalTheory.T.exists_volumeOne_measure_definite_openCompact B KB dB lB
  obtain ⟨μ₀, 𝓕₀, h₀⟩ := GlobalTheory.T.exists_volumeOne_measure_definite_openCompact B K₀ dB l₀
  exact ⟨⟨A, B, rA, rB, ιA, ιB, KA, KB, μA, μB⟩, K₀, μ₀,
    ⟨⟨gA, gB, dA, dB, iA, iB, sA, sB, qA, qB, lA, lB, mA, mB, hA.1.1, hB.1.1, ⟨_, hA⟩, ⟨_, hB⟩⟩, pA, pB⟩, l₀, m₀, ⟨_, h₀⟩⟩
end GlobalTheory.NormExact
