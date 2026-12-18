-- Prove2me | solution 1 for GlobalTheory.PdvClose.at_of_true_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:21:41.737764+00:00
-- url     : https://prove2.me/submissions/9ce9a5e3-2c70-4959-94a4-3edd677aeb18

import Mathlib
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_6a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelPairScalarsIsUnitTrueColumnsStatement
import Definitions.hex_ef.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroTrivialStabilisersTrueColumnsStatement
import Definitions.hex_91.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConditionsAtStandardKernelComparisonTrueColumnsStatement
import Definitions.hex_83.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelClassSumsCarryChainComplexFormsStatement
import Definitions.hex_73.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelEntriesHypOfColumnSidePropertiesStatement
import Definitions.hex_57.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleKernelSeriesInertPrimeNonConjugateFrobStatement
import Definitions.hex_7a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusConjugationConditionsAdaptedKernelDatumStatement
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrbitBoundStandardSeriesInertPlacesStatement
import Definitions.hex_8f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumEntriesIntegralAwayFromDStatement
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumThetaSeriesShapeAtDAdaptedBasesStatement
import Definitions.hex_6a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedThetaCMCurveTheoremsOfAlgebraicTranslaStatement
import Definitions.hex_f2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JacobiOfClass
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
import Definitions.hex_56.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtOfTrueColumns
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX
import Theorems.hex_12.hex_87.Thm_Formalism_L2_Th1_F_Hk1_row
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7e.hex_82.Thm_GlobalTheory_KerStd_HostInert_hostAt_inert
import Theorems.hex_fe.hex_97.Thm_GlobalTheory_T_admissibleKernelSeries_inertPrime_nonConjugateFrobenius
import Theorems.hex_04.hex_14.Thm_GlobalTheory_T_conditions_at_standardKernelComparison_trueColumns
import Theorems.hex_07.hex_88.Thm_GlobalTheory_T_frobeniusConjugation_conditions_adaptedKernelDatum
import Theorems.hex_e5.hex_09.Thm_GlobalTheory_T_jetIntegralityBis_ofKer_of_hyp
import Theorems.hex_f6.hex_77.Thm_GlobalTheory_T_kernelClassSums_carry_chainComplexForms
import Theorems.hex_53.hex_65.Thm_GlobalTheory_T_kernelDatum_thetaSeries_shape_at_d_adaptedBases
import Theorems.hex_8e.hex_82.Thm_GlobalTheory_T_kernelEntries_hyp_of_columnSideProperties
import Theorems.hex_d9.hex_25.Thm_GlobalTheory_T_kernelPairScalars_isUnit_trueColumns
import Theorems.hex_72.hex_27.Thm_GlobalTheory_T_normalisedThetaCMCurveTheorems_of_algebraicTranslates
import Theorems.hex_55.hex_a3.Thm_GlobalTheory_T_orbitBound_standardSeries_inertPlaces
import Theorems.hex_22.hex_aa.Thm_GlobalTheory_T_stab0_rec7_of_levelData
import Theorems.hex_3b.hex_f5.Thm_P2M_GlobalTheory_PdvKm_kmapRat_kerEntC__679681a90dfb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PdvClose
namespace GlobalTheory.PdvClose
theorem _root_.solution : Formalism.L2.KerInert.AlgTAll → Formalism.L2.KerInert.GenusOneModelExistsLattice → Formalism.L2.KerInert.Rep.CurveDict → Formalism.L2.KerInert.IntInert → ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (l0 : I.Law0 l), ∀ (L : SizeData₂ (I.rec7 l Z)) (hT : GatTies (I.rec7 l Z)) (Gi : G.Inst (I.rec7 l Z) L) (Gl : G.LatInst (I.rec7 l Z)) (K : G.Consts) (Y : DivX (I.rec7 l Z)) (cX : ExtraC) (ex : Extra (I.rec7 l Z) L hT Gi Gl K Y cX) (t : KerEntTied ex), GlobalTheory.Pdv.ColNorm I → ColIn.JetsIn I → ex.tw = I.tw l l0 Z → I.StdKer l Z t → GlobalTheory.Pdv.IsEntC t → t.Adapted → t.TopPinned → 3 ≤ B.host.splitBound → 5 ≤ K.dl1 → 4 ≤ K.dl2 → (∀ Ee : OrbitPlaces.Ent (I.rec7 l Z), OrbitPlaces.Shape (I.rec7 l Z) L Gi Ee ∧ ∀ u, ∀ j < B.R.m, ∀ s ∈ B.host.TT, Ee.row u j (false, s) 0 - Ee.row u j (false, s) 1 ≤ 2 * L.sc.a) → GlobalTheory.Pdv.At ex t.ent := by
  intro hAlg hG1 hCD hII B X I hOk hPins l Z l0 L hT Gi Gl K Y cX ex t hNorm hJets htw hStd hEntC hAd hTop hsplit hdl1 hdl2 hSh
  have hDuty : GlobalTheory.Pdv.Duty t := GlobalTheory.T.conditions_at_standardKernelComparison_trueColumns I hOk hPins l Z l0 L hT Gi Gl K Y cX ex t hNorm hJets htw hStd hEntC
  have hHyp : t.Hyp := GlobalTheory.T.kernelEntries_hyp_of_columnSideProperties _ L hT Gi Gl K Y cX ex t hDuty.col hTop
  have hInp : GlobalTheory.ThLoc.Inputs := GlobalTheory.T.normalisedThetaCMCurveTheorems_of_algebraicTranslates hAlg
  have hHost := GlobalTheory.KerStd.HostInert.hostAt_inert hG1 hCD hII
  obtain ⟨P, Bf, hK, he⟩ := hEntC
  obtain ⟨t', hc', hf'⟩ := hDuty.forms
  obtain ⟨ep, be, hBe, h0⟩ := GlobalTheory.T.admissibleKernelSeries_inertPrime_nonConjugateFrobenius hAlg hHost _ L hT Gi Gl K Y cX ex t hHyp hAd hsplit
  refine ⟨⟨GlobalTheory.T.kernelPairScalars_isUnit_trueColumns I hOk hPins l Z L hT Gi Gl K Y cX ex t hStd,
    GlobalTheory.PdvKm.kmapRat_kerEntC' t P Bf hK he hDuty.rk,
    GlobalTheory.T.kernelClassSums_carry_chainComplexForms _ L hT Gi Gl K Y cX ex t' hc' hf',
    GlobalTheory.T.stab0_rec7_of_levelData I hOk hPins l Z ex.lev⟩, ep, be, (fun _ _ => -1), h0,
    GlobalTheory.T.frobeniusConjugation_conditions_adaptedKernelDatum hAlg hHost _ L hT Gi Gl K Y cX ex t hHyp hAd hsplit ep be _, ?_,
    GlobalTheory.T.jetIntegralityBis_ofKer_of_hyp hInp _ L hT Gi Gl K Y cX ex t hHyp hsplit ep be _,
    GlobalTheory.T.kernelDatum_thetaSeries_shape_at_d_adaptedBases hInp _ L hT Gi Gl K Y cX ex t hHyp hAd ep be _,
    (hSh _).1⟩
  exact GlobalTheory.T.orbitBound_standardSeries_inertPlaces _ L Gi K _ (hSh _).1 (hSh _).2 hdl1 hdl2 hBe rfl
end GlobalTheory.PdvClose
