-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.indicator_mul_mem_latOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:06:02.917484+00:00
-- url     : https://prove2.me/submissions/bae81164-e4d4-4d7d-9d36-2abf00117784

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
import Definitions.hex_c8.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationComponentUniqueStatement
import Definitions.hex_c0.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IndepPts
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_83.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspLatticeMulComponentSection
import Theorems.hex_d3.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Rec_LatMul_evI_of_isBC
import Theorems.hex_0d.hex_d7.Thm_Formalism_L2_Pj_nval_ne_bot
import Theorems.hex_58.hex_88.Thm_Formalism_L2_Pj_vAtV_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_88.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_latIn
import Theorems.hex_f5.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Rec_mem_latIn
import Theorems.hex_23.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_Ref_IsFinExt_nval_eq
import Theorems.hex_da.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Ref_IsFinExt_overLa
import Theorems.hex_c3.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Ref_pjSys_val_mk
import Theorems.hex_19.hex_74.Thm_GlobalTheory_CompanionTheory_Relay_valuation_component_unique
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_df.hex_d5.Thm_GlobalTheory_T_valuation_component_unique
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open GlobalTheory.CompanionTheory.Ar.Rec.LatMul
namespace GlobalTheory.CompanionTheory.Ar.Rec
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (h : GenFrEx Xo c) (e : Comp Xo c → Rul Xo c), CompLaws U h e → Ref.UnifAll Xo c → ∀ (a : WZ E) (Z : Comp Xo c) (w : Rul Xo c), w ∈ (Ref.pjSys Xo c).lat (cuspZ Xo c U a) → e Z * w ∈ latOn U h a Z := by
  intro E _ _ _ H Dw l Xo c r U h e hL hU a Z w hw
  have hI := GlobalTheory.T.valuation_component_unique E H Dw l Xo c r U h e hL
  refine (mem_latIn _ _ _ _).2 ⟨(hI.2.2 a).1 Z w hw.1, ?_⟩
  rintro la _ ⟨⟨q, T, io, e', ho, y, hy, eta, heta, rfl⟩, rfl⟩
  have hv : ∃ Z₀, _ := hI.1 la _ ⟨⟨_, T, io, e', ho, y, hy, eta, heta, rfl⟩, rfl⟩
  obtain ⟨T', φV, φ, r', z, t, hfin, hbc, hz, hphi⟩ := hU la T io e' ho y hy
  have hw0 : (0 : EReal) ≤ nval T.V e' (evI y w) := by
    have h0 := hw.2 la (show (Ref.pjSys Xo c).Pt la from PtV.mk la (hfin.overLa ho) z hz t hphi)
    rw [Ref.pjSys_val_mk Xo c la (hfin.overLa ho) z hz t hphi w,
      evI_of_isBC hL.evalWD w hw.1.1.1 y z hbc, hfin.nval_eq] at h0
    exact h0
  obtain ⟨Z₀, h0, h1⟩ := hv
  let p : PtV Xo c (algCls Xo c) Unit (fun _ _ _ _ => True) la := PtV.mk la ho y hy eta heta
  have hmul : vAtV p (e Z * w) =
      vAtV p (e Z) + nval T.V e' (evI y w) := vAtV_mul _ _ _
  show (0 : EReal) ≤ vAtV p (e Z * w)
  rw [hmul]
  by_cases hZ : Z = Z₀
  · subst hZ
    have h0' : vAtV p (e Z) = 0 := h0
    rw [h0', zero_add]
    exact hw0
  · have h1' : vAtV p (e Z) = ⊤ := (h1 Z hZ).1
    rw [h1', EReal.top_add_of_ne_bot (nval_ne_bot _ _)]
    exact le_top
end GlobalTheory.CompanionTheory.Ar.Rec
