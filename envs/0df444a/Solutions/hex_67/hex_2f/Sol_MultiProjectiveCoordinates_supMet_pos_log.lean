-- Prove2me | solution 1 for MultiProjectiveCoordinates.supMet_pos_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:37:58.350166+00:00
-- url     : https://prove2.me/submissions/0ee56dd2-7cfd-49f0-bde9-a6fada476e70

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_7d.hex_27.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_SupMetricCombinationBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open MultiProjectiveCoordinates
namespace MultiProjectiveCoordinates
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {𝕜 : Type} [NormedField 𝕜]
    (z : (Σ k, ι k) → 𝕜) (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) (a : K → ℤ) :
    0 < supMet a z ∧ Real.log (supMet a z) = ∑ k, (a k : ℝ) * Real.log ‖fun i : ι k => z ⟨k, i⟩‖ := by
  have hN : ∀ k, 0 < ‖fun i : ι k => z ⟨k, i⟩‖ := by
    intro k
    obtain ⟨i, hi⟩ := hz k
    refine norm_pos_iff.2 fun h => hi ?_
    exact congrFun h i
  refine ⟨Finset.prod_pos fun k _ => zpow_pos (hN k) _, ?_⟩
  unfold supMet
  rw [Real.log_prod fun k _ => (zpow_pos (hN k) _).ne']
  exact Finset.sum_congr rfl fun k _ => Real.log_zpow _ _
end MultiProjectiveCoordinates
