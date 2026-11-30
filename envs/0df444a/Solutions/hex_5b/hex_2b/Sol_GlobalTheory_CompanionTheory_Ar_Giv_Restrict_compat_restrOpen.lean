-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Restrict.compat_restrOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:29:55.491216+00:00
-- url     : https://prove2.me/submissions/4d641b63-72be-46a4-bca4-ca5998054489

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Restrict
noncomputable section
open ReciprocityTheory.AnForm.M.SimpleNormalCrossingSliceCharts Set
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.Restrict
theorem _root_.solution {e : ℕ} {A : FinHolAtlas e X}
    {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} (hc : IsCompatChart A ψ) {V : Set X}
    (hV : IsOpen V) : IsCompatChart A (ψ.restrOpen V hV) := by
  intro j
  refine ⟨(hc j).1.mono ?_, (hc j).2.mono ?_⟩
  · rintro z ⟨hz, hz2⟩
    exact ⟨hz, hz2.1⟩
  · rintro z ⟨hz, hz2⟩
    exact ⟨hz.1, hz2⟩
end GlobalTheory.CompanionTheory.Ar.Giv.Restrict
