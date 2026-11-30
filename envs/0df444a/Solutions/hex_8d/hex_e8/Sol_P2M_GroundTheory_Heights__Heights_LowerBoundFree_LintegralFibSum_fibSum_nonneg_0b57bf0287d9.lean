-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_fibSum_nonneg_0b57bf0287d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:18:49.412367+00:00
-- url     : https://prove2.me/submissions/d3002cde-2c75-48e3-81f7-aff58128be71

import Mathlib
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_6e.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LintegralFibSum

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
open MeasureTheory Set Filter Function ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.LintegralFibSum
variable {e : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.LintegralFibSum
theorem _root_.solution (D : Set (Fin e → ℂ)) (Q : (Fin e → ℂ) → (Fin e → ℂ)) {h : (Fin e → ℂ) → ℝ}
    (hh : ∀ u, 0 ≤ h u) (y : Fin e → ℂ) : 0 ≤ fibSum D Q h y :=
  finsum_nonneg fun u => finsum_nonneg fun _ => div_nonneg (hh u) (by unfold jacN; positivity)
end GroundTheory.Heights₂.Heights.LowerBoundFree.LintegralFibSum
