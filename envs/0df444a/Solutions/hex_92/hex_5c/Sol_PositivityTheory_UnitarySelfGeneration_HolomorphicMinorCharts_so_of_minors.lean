-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.so_of_minors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:17:09.515621+00:00
-- url     : https://prove2.me/submissions/0b18bd87-2234-4ae4-9830-b550a0e06b47

import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology Set
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
theorem _root_.solution {z z' : (Σ k, ι k) → ℂ} (h : Minors z z') (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0)
    (hz' : ∀ k, ∃ i, z' ⟨k, i⟩ ≠ 0) : SameOrbit z z' := by
  choose p hp using hz'
  have key : ∀ k i, z ⟨k, i⟩ = z ⟨k, p k⟩ / z' ⟨k, p k⟩ * z' ⟨k, i⟩ := fun k i => by
    have := h k i (p k)
    have h0 := hp k
    field_simp
    rw [this]
  refine ⟨fun k => z ⟨k, p k⟩ / z' ⟨k, p k⟩, fun k h0 => ?_, funext fun q => key q.1 q.2⟩
  obtain ⟨i, hi⟩ := hz k
  exact hi (by rw [key k i, show z ⟨k, p k⟩ / z' ⟨k, p k⟩ = 0 from h0, zero_mul])
end PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
