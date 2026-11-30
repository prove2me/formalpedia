-- Prove2me | solution 1 for RootFieldNumerics.A1.dl_sumPot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:47:11.300922+00:00
-- url     : https://prove2.me/submissions/9aa7d279-7464-4370-be11-840cfbfbaf9f

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_4d.hex_34.Def_Development_WeilBound_CoreStatements_FlagImmersions_IsPotentialSumPot
import Theorems.hex_68.hex_9f.Thm_RootFieldNumerics_A1_c2
import Theorems.hex_54.hex_f5.Thm_RootFieldNumerics_A1_levi_sum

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
theorem _root_.solution {A : FinHolAtlas e X} {σ : Type} [Fintype σ] (c : σ → ℝ) {P : σ → LocPot X}
    (hP : ∀ a, IsPotential A (P a)) (j : Fin A.n) {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target)
    (w : Fin e → ℂ) : dl A (sumPot c P) j y w = ∑ a, c a * dl A (P a) j y w :=
  levi_sum Finset.univ c (fun a => (P a).φ ((A.chart j).symm y) ∘ (A.chart j).symm)
    (fun a => c2 (hP a) _ j hy ((P a).mem_U _)) w
end RootFieldNumerics.A1
