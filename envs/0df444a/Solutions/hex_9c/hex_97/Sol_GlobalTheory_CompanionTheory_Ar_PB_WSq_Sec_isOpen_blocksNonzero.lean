-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.isOpen_blocksNonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:23:13.935163+00:00
-- url     : https://prove2.me/submissions/fd70eec2-331e-46fd-9da2-d6e6a662e7bc

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_93.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartTransitionAnalyticStatement
import Definitions.hex_8a.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFsInvPow
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Definitions.hex_f9.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartLocalCoordinates
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec
theorem _root_.solution {κ : Type} [Fintype κ] (ρ : κ → Type) :
    IsOpen {z : (Σ k, ρ k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by
  simp only [Set.setOf_forall, Set.setOf_exists]
  exact isOpen_iInter_of_finite fun k => isOpen_iUnion fun i =>
    isOpen_ne_fun (continuous_apply _) continuous_const
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec
