-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_differentiable_segre_a35c5fbbf476
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:44:49.567841+00:00
-- url     : https://prove2.me/submissions/0c1e86cd-b55b-4cd1-a924-0599cac6210a

import Mathlib
import Definitions.hex_1f.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryPtsNull
import Definitions.hex_9e.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBoundaryPtsNull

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
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] :
    Differentiable ℂ (segre : ((Σ k, ι k) → ℂ) → ((k : K) → ι k) → ℂ) := by
  refine differentiable_pi.2 fun i => ?_
  unfold segre
  fun_prop
end GroundTheory.Heights₂.Heights.LowerBoundFree
