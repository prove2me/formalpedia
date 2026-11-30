-- Prove2me | solution 1 for RootFieldNumerics.A1.c2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:57:49.187439+00:00
-- url     : https://prove2.me/submissions/808c0b08-988d-4d0e-9b87-85c853f15545

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_4d.hex_34.Def_Development_WeilBound_CoreStatements_FlagImmersions_IsPotentialSumPot
import Theorems.hex_c0.hex_31.Thm_ReciprocityTheory_AnForm_M_contDiffAt_of_isPotential
import Theorems.hex_0c.hex_a1.Thm_ReciprocityTheory_AnForm_M_two_le_infty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.A1
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Filter Topology GlobalTheory.CompanionTheory.Ar.PB
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace RootFieldNumerics.A1
theorem _root_.solution {A : FinHolAtlas e X} {P : LocPot X} (hP : IsPotential A P) (x : X) (j : Fin A.n) {y : Fin e → ℂ}
    (hy : y ∈ (A.chart j).target) (hx : (A.chart j).symm y ∈ P.U x) :
    ContDiffAt ℝ 2 (P.φ x ∘ (A.chart j).symm) y :=
  (contDiffAt_of_isPotential A P hP x j ⟨hy, hx⟩).of_le two_le_infty
end RootFieldNumerics.A1
