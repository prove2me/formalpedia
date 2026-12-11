-- Prove2me | solution 1 for GlobalTheory.Core.Deg.ptWide_at_record_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T05:01:11.714941+00:00
-- url     : https://prove2.me/submissions/ec0c4e0a-8bf4-4170-aff1-eb6d91575e27

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_bd.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CollSBound
import Definitions.hex_94.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopEvaluationThresholdZero
import Definitions.hex_bc.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DegenerateConstant
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DiscreteSeriesDegreeBound
import Definitions.hex_e4.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyStatementOfAbsAndVandermonde
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_GammaRangeOfSizeHypotheses
import Definitions.hex_80.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DiagSmall
import Definitions.hex_26.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FinrankLeRankOnAdd
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_73.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ExpQuarterMulExpQuarterLeTwo
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BesselFormsTrivialNeBot
import Definitions.hex_a4.hex_09.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__AutomorphicFormsFiniteUnitaryIff_abc7d3351fe22086
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_a5.hex_a9.Def_Formalism_PeriodIntegrals_BesselMapUniq
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CorankOneIsEquivalenceOnRow
import Definitions.hex_14.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCLC
import Definitions.hex_70.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FinXClosed
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_StepLocGenPinnedGP
import Definitions.hex_07.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqNml
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_StepAnalyticConstantsP
import Definitions.hex_2d.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataChoiceLeaves
import Definitions.hex_12.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpUnifPOf
import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Definitions.hex_ea.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBChain
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HypOfUniqGap
import Definitions.hex_bc.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMultiplicityOneLargeGapAndWhittakerBessel
import Definitions.hex_85.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneBesselTorusTranslatesLargeGap
import Definitions.hex_51.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselPointwiseBoundAtLargeGaps
import Definitions.hex_f2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqBesselFunctionLargeGaps
import Definitions.hex_12.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesCoefPointwiseBoundUnconditional
import Definitions.hex_cd.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ElementarySizeBoundsOfSizeHypotheses
import Definitions.hex_38.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormSqLeadMinorTurnP
import Definitions.hex_09.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceExpansion
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_ed.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AmpleThetaWideRangeLargeConstants
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_03.hex_67.Thm_Formalism_MainNotions_AuxiliaryNormPrimes_plancherelBoundOneParameter_of_uniformity
import Theorems.hex_88.hex_97.Thm_Formalism_MainNotions_BridgeLemma_stdOfHyp_rec
import Theorems.hex_ec.hex_b0.Thm_Formalism_MainNotions_OnePlaceEstimates_upper_bound_mono_constant
import Theorems.hex_14.hex_a9.Thm_Formalism_MainNotions_OnePlaceExpansion_frame_bound_of_bessel_torus
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_0e.hex_fa.Thm_GlobalTheory_AmpBesselGap_ampIsBessel
import Theorems.hex_ee.hex_1b.Thm_GlobalTheory_AmpBessel_ampIsBessel
import Theorems.hex_ab.hex_ce.Thm_GlobalTheory_AmpTKGapOne_oneBesselTor_of_gapHyp
import Theorems.hex_4b.hex_aa.Thm_GlobalTheory_Core_Deg_elementary_size_bounds_of_size_hypotheses
import Theorems.hex_82.hex_87.Thm_GlobalTheory_FrameTurn_frameChange_of_frames
import Theorems.hex_ed.hex_64.Thm_GlobalTheory_GapIn_hyp_of_uniqGap
import Theorems.hex_94.hex_58.Thm_GlobalTheory_bp_forms_of_gapIn_thmBpDS
import Theorems.hex_3d.hex_c9.Thm_GlobalTheory_discreteSeriesCoef_pointwiseBound
import Theorems.hex_15.hex_d8.Thm_GlobalTheory_uniqGap_and_besselOfW
import Theorems.hex_05.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_HpkMatrixVectorIdentities_thr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma GlobalTheory.Core.Deg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Deg
namespace GlobalTheory.Core.Deg
theorem _root_.solution : ∀ Cg cb Cu cT CT C0 : ℝ, ∃ C : ℝ, ∀ Cn : ℝ, ∃ thr : ℝ, ∀ (D : D7) (large₂ : SizeData₂ D) (C' Cl : ℝ), thr ≤ C' → thr ≤ Cl → Ties D → Formalism.L2.SG.RowsConc.TFrameAt D → VanishingOnXAndXPlusBranching.adm1 D large₂ C' Cl Cg cb Cu cT CT C0 Cn 1 C := by
  intro Cg cb Cu cT CT C0
  have hDB : GlobalTheory.GapIn.Hyp := GlobalTheory.GapIn.hyp_of_uniqGap GlobalTheory.uniqGap_and_besselOfW.1
  have hBp : BpJoin.ThmBpDS := GlobalTheory.discreteSeriesCoef_pointwiseBound
  obtain ⟨Cgf, hOB⟩ := GlobalTheory.AmpTKGapOne.oneBesselTor_of_gapHyp hDB
  obtain ⟨Cf, hCf, hFrm⟩ := GlobalTheory.FrameTurn.frameChange_of_frames 1 Cgf 2 zero_le_one (by norm_num)
  obtain ⟨Cb, Cg₀, hB⟩ := GlobalTheory.bp_forms_of_gapIn_thmBpDS hDB hBp 1
  obtain ⟨Ca, hCa, hAmp⟩ := GlobalTheory.AmpBesselGap.ampIsBessel hDB Cg cb Cu cT CT C0 1
  refine ⟨max (Ca + max (max 2 Cu) (max CT (1 / 8 + 2 * Cg)) * (Cf + max Cb 0 + Cf * max Cb 0)) (max Cb 0),
    fun Cn => ?_⟩
  obtain ⟨m₀, hm₀⟩ := hAmp Cn
  obtain ⟨Cs₀, hCs₀⟩ := hFrm Cn
  obtain ⟨thr, hthr⟩ := GlobalTheory.Core.Deg.elementary_size_bounds_of_size_hypotheses (max m₀ (max (128 * |max Cg₀ Cs₀|) (200 * |Cn|)))
  refine ⟨thr, fun D large₂ C' Cl hC' hCl hTies hTF => ?_⟩
  intro hH
  obtain ⟨h1000, -, hM, -, hrd, -⟩ := hthr D large₂ C' Cl Cg cb Cu cT CT hC' hCl hH.1
  have hβ2 : (2 : ℝ) ≤ max (max 2 Cu) (max CT (1 / 8 + 2 * Cg)) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hStd : Bridge.StdOfHyp D large₂ C' Cl Cg cb Cu cT CT C0 1 (max Cg₀ Cs₀) (200 * |Cn|)
      (max (max 2 Cu) (max CT (1 / 8 + 2 * Cg))) :=
    stdOfHyp_rec D large₂ C' Cl Cg cb Cu cT CT C0 1 (max Cg₀ Cs₀) (200 * |Cn|) _ (by linarith) zero_le_one hβ2
      (le_trans (le_max_right _ _) (le_max_left _ _))
      (by rw [mul_one]; exact le_trans (le_max_left _ _) (le_max_right _ _))
      (by rw [mul_one]; exact le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM)
      (by
        rw [abs_of_nonneg (by positivity)]
        exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM)
  have h47 : OnePlaceEstimates.UniformityTheoremBPrime D 1 Cn (max Cg₀ Cs₀) (200 * |Cn|) (max Cb 0) :=
    OnePlaceEstimates.upper_bound_mono_constant D zero_lt_one (le_max_left _ _)
      ((hB (max Cg₀ Cs₀) (le_max_left _ _)).2.2 D Cn (200 * |Cn|)
        (mul_le_mul_of_nonneg_left (le_abs_self Cn) (by norm_num)))
  have hFr : Bridge.FrameChange D 1 (max Cg₀ Cs₀) Cn Cf :=
    hCs₀ (max Cg₀ Cs₀) (le_max_right _ _) D (Formalism.MainNotions.OnePlaceExpansion.frame_bound_of_bessel_torus D Cgf 2 le_rfl (hOB D))
  exact AuxiliaryNormPrimes.plancherelBoundOneParameter_of_uniformity D large₂ C' Cl Cg cb Cu cT CT C0 Cn 1 Ca 1 Cf (max Cg₀ Cs₀) (200 * |Cn|) _ (max Cb 0) _
    (hm₀ D large₂ C' Cl h1000 hrd (le_trans (le_max_left _ _) hM) hTies.cdScale_tie) hFr hStd (fun _ => hTF) h47
    (by linarith) (le_max_right _ _) hCa hCf (le_max_left _ _) (le_max_right _ _) hH
end GlobalTheory.Core.Deg
