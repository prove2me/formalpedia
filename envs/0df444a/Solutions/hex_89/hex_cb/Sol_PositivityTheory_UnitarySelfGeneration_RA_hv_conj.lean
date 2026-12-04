-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.RA.hv_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:17:29.215067+00:00
-- url     : https://prove2.me/submissions/123cc3d3-7224-43b9-bd7f-06088f9ce1c3

import Mathlib
import Definitions.hex_33.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameLocalBound
import Definitions.hex_dc.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagEqualChangeLowerTriangularStatement
import Definitions.hex_fc.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameSectionBound
import Definitions.hex_a1.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagXdeg
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_28.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCompactificationInteriorPoint
import Definitions.hex_76.hex_f8.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_FiniteEtaleSurjectiveOfPullback
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_BcExAll
import Definitions.hex_e6.hex_5a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YReadArchA
import Theorems.hex_12.hex_bc.Thm_PositivityTheory_UnitarySelfGeneration_RA_aeval_conj
import Theorems.hex_dd.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Small_ReadFinTest_hasVal_unique
import Theorems.hex_4e.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hasVal_unique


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
open AlgebraicGeometry CategoryTheory
noncomputable section
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.RA
open GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.FrameValue
open GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest (hasVal_unique)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
namespace PositivityTheory.UnitarySelfGeneration.RA
theorem _root_.solution {a : K → ℤ} {s : Ω} {z : (Σ k, ι k) → ℂ} {w : ℂ} (h : Small.HasVal y a s z w) :
    Small.HasVal y a s (fun p => starRingEnd ℂ (z p)) (starRingEnd ℂ w) := by
  obtain ⟨dg, dh, g, f, hg, hf, hd, e, hz0, ez⟩ := h
  refine ⟨dg, dh, g, f, hg, hf, hd, e, ?_, ?_⟩
  · rw [aeval_conj]
    exact (map_ne_zero _).2 hz0
  · rw [aeval_conj, aeval_conj, ez, map_mul]
end PositivityTheory.UnitarySelfGeneration.RA
