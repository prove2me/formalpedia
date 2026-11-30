-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_iff_ed4af8d9ca80
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:02:08.29325+00:00
-- url     : https://prove2.me/submissions/870ce032-aa8d-44e7-99b1-21e214b0c0c0

import Mathlib
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_26.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsMultiHomogChartMonomial
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
theorem _root_.solution {s : Ω} {v : ℂ} :
    IsValueAt y s z v ↔ IndefiniteRowSideFullHecke.LowerBoundFree.IsValueAt y s z v := by
  constructor
  · rintro ⟨d, g, h, hg, hh, hy, hyg, hz, hv⟩
    exact ⟨d, g, h, hg, hh, hy, hyg, hz, by rw [hv, div_mul_cancel₀ _ hz]⟩
  · rintro ⟨d, g, h, hg, hh, hy, hyg, hz, hv⟩
    exact ⟨d, g, h, hg, hh, hy, hyg, hz, by rw [hv, mul_div_cancel_right₀ _ hz]⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
