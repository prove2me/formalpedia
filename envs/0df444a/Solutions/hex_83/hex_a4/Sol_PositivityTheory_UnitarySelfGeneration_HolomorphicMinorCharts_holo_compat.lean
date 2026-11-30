-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.holo_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:29:48.633737+00:00
-- url     : https://prove2.me/submissions/299d9cca-ab13-4cfe-86c7-9869daa358c4

import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Theorems.hex_c7.hex_32.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_analyticAt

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
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
theorem _root_.solution {A : FinHolAtlas e X} {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} (hψ : IsCompatChart A ψ)
    {U : Set X} {g : X → ℂ} (hg : A.HoloOn U g) {v : Fin e → ℂ} (hv : v ∈ ψ.target) (hU : ψ.symm v ∈ U) :
    AnalyticAt ℂ (g ∘ ψ.symm) v := by
  obtain ⟨j, hj⟩ := A.cover (ψ.symm v)
  have h1 := holo_analyticAt hg j hj hU
  have h2 : AnalyticAt ℂ (A.chart j ∘ ψ.symm) v := (hψ j).2 v ⟨hv, hj⟩
  refine (AnalyticAt.comp (f := A.chart j ∘ ψ.symm) h1 h2).congr ?_
  filter_upwards [(ψ.isOpen_inter_preimage_symm (A.chart j).open_source).mem_nhds ⟨hv, hj⟩] with w hw
  simp only [Function.comp_apply]
  rw [(A.chart j).left_inv hw.2]
end PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
