-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh.base_orbit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:52:13.067103+00:00
-- url     : https://prove2.me/submissions/b0f3badf-c28c-4900-8487-1e4c4eb4709e

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftToLogResolutionAnalytic
import Definitions.hex_5d.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticSpaceNonempty
import Definitions.hex_e5.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticProjectionBijective
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Definitions.hex_05.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentPluckerOrbit
import Definitions.hex_f6.hex_29.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointInMultiprojectivePoints
import Definitions.hex_28.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionThirdStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicCompositionStatement
import Definitions.hex_c6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentArithVarietyFirstStatement
import Definitions.hex_55.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionFifth
import Theorems.hex_9e.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_base_orbit
import Theorems.hex_b4.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensR_orbit_symm
import Theorems.hex_45.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_Cell_orbit_basePart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
theorem _root_.solution {σ : Type} (blk : σ → Option K) {z z' : (Σ k, ι k) → ℂ} (h : SameOrbit z z') :
    SameOrbit (basePart blk z) (basePart blk z') := by
  first
  | exact (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.DensR.orbit_symm (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.Cell.orbit_basePart blk (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.DensR.orbit_symm h)))
  | (intros; exact (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.DensR.orbit_symm (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.Cell.orbit_basePart blk (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.DensR.orbit_symm h))))
  | (apply GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.Cell.orbit_basePart <;> first | assumption | infer_instance)
