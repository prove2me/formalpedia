-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.y_val_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:59:22.842841+00:00
-- url     : https://prove2.me/submissions/22e87b25-ba0b-4015-a803-fdfb0c08616e

import Mathlib
import Definitions.hex_42.hex_d9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CInfGood
import Definitions.hex_f7.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BcMapBcVec
import Definitions.hex_ef.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_FlatChernWeightEqOfIndependence
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_42.hex_25.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_RegularFormsIsBundleProjectiveCover
import Definitions.hex_17.hex_e9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwistedDualRegularFormsFiniteCover
import Definitions.hex_30.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CuspOnto
import Definitions.hex_c4.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AdelicGLLastRowAndDetModuleUnderLeftMultiplicati
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_0e.hex_a7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_SmallOnTower
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_ea.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_ShareLow
import Definitions.hex_0a.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_LineDegreeClosedFormula
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_e1.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompactificationCompEquiv
import Definitions.hex_62.hex_49.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsNormalChartsOfCoveringCharts
import Definitions.hex_80.hex_a8.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YValComp
import Theorems.hex_a8.hex_71.Thm_PositivityTheory_UnitarySelfGeneration_YValComp_part1
import Theorems.hex_79.hex_21.Thm_PositivityTheory_UnitarySelfGeneration_YValComp_part2
import Theorems.hex_ac.hex_0f.Thm_PositivityTheory_UnitarySelfGeneration_YValComp_part3
import Theorems.hex_21.hex_54.Thm_Formalism_L2_Pj_CompFin_finite_comp
import Theorems.hex_31.hex_eb.Thm_Formalism_Q3_CMConjugation_part1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6b.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Rec_sections_generic_indicators
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open YValComp
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (h : GenFrEx Xo c) (e : Comp Xo c → Rul Xo c), CompLaws U h e → (∀ la, ∀ v ∈ valSet Xo c (algCls Xo c) la, ∃ Z, v (e Z) = 0 ∧ ∀ Z', Z' ≠ Z → v (e Z') = ⊤ ∧ ∀ a, ∀ f ∈ cuspOn U h a Z', v f = ⊤) ∧ (∀ la Z, ∃ v ∈ valSet Xo c (algCls Xo c) la, v (e Z) = 0) ∧ ∀ a, (∀ Z, ∀ f ∈ cuspZ Xo c U a, e Z * f ∈ cuspOn U h a Z) ∧ ⨆ Z, cuspOn U h a Z = cuspZ Xo c U a := by
  intro E _ _ _ H Dw l Xo c r U h e L
  refine ⟨part1 L, part2 L, fun a => ⟨part3 L a, le_antisymm (iSup_le fun Z => inf_le_left) fun f hf => ?_⟩⟩
  obtain ⟨-, -, -, -, -, i6⟩ := sections_generic_indicators E H Dw l Xo c r U h e L
  have hfin : Finite (Comp Xo c) := Formalism.L2.Pj.CompFin.finite_comp Xo c
  let := Fintype.ofFinite (Comp Xo c)
  rw [finsum_eq_sum_of_fintype] at i6
  rw [← one_mul f, ← i6, Finset.sum_mul]
  exact Submodule.sum_mem _ fun Z _ => Submodule.mem_iSup_of_mem Z (part3 L a Z f hf)
end PositivityTheory.UnitarySelfGeneration
