-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.GraphTrick.rt_ae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:46:08.389149+00:00
-- url     : https://prove2.me/submissions/8fcee2ba-50e5-4efb-9e03-005e0c4620d3

import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_73.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SqIntA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.GraphTrick
variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ρ : G → (H →L[ℂ] H)) (hR : ∀ h : G, MeasurePreserving (fun g => g * h) μ μ)
namespace ReciprocityTheory.ChartRestriction.DS.GraphTrick
theorem _root_.solution (h : G) (f : Lp ℂ 2 μ) : (rt hR h f : G → ℂ) =ᵐ[μ] fun g => f (g * h) := by
  first
  | exact Lp.coeFn_compMeasurePreserving f (hR h)
  | (unfold rt; exact Lp.coeFn_compMeasurePreserving f (hR h))
end ReciprocityTheory.ChartRestriction.DS.GraphTrick
