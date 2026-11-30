-- Prove2me | solution 1 for GlobalTheory.T.sup_metric_combination_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:31:35.711905+00:00
-- url     : https://prove2.me/submissions/870c4637-9a31-4c95-a03a-7971edab8afd

import Mathlib
import Definitions.hex_61.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SupMetricCombinationBound
import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_08.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SupMetricCombinationBoundStatement
import Theorems.hex_eb.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Small_supMet_line_le_record


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] (N : ℕ) (R : RootModel Ψ N) (lam : Wt Ψ N) (n' : Option (Ψ × Fin N) → ℤ) (p : ℕ) [Fact p.Prime] (z : (Σ k, R.ι k) → PadicAlgCl p) (rec : Ψ × Fin N → ℝ) (θ : ℝ), (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → (∀ j, (n' j : ℝ) = R.coef lam 0 j) → (∀ r, 0 < rec r) → (∀ r, |Real.log (supMet (R.xdeg r) z) - Real.log (rec r)| ≤ θ * Real.log p) → supMet (combLine (R.line 1) n').a z ≤ (p : ℝ) ^ (θ * l1 lam) * ∏ r, rec r ^ n' (some r) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Small.supMet_line_le_record | exact GlobalTheory.CompanionTheory.Ar.Small.supMet_line_le_record | (intros; apply GlobalTheory.CompanionTheory.Ar.Small.supMet_line_le_record <;> assumption)
end _root_.GlobalTheory.T
