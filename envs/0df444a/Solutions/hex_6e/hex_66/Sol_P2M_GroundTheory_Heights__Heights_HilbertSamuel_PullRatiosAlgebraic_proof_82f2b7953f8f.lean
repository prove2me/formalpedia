-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullRatiosAlgebraic_proof_82f2b7953f8f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:07:57.225392+00:00
-- url     : https://prove2.me/submissions/cbb67b1e-4c46-4591-a97f-969d6e4f92aa

import Mathlib
import Definitions.hex_55.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeDegree
import Definitions.hex_b3.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullGradedAlgebraic
import Definitions.hex_de.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullRatiosAlgebraic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PullRatiosAlgebraic
theorem _root_.solution (h₁ : PullConeNull.Statement) (h₂ : PullConeDegree.Statement)
    (h₃ : PullGradedAlgebraic.Statement) : PullRatiosAlgebraic.Statement := by
  intro K _ ι _ Ω _ _ y D e L hy he hL hz
  obtain ⟨N, hN⟩ := h₁ K ι Ω y D L hz
  exact h₃ K ι Ω y D e L (fun k => e k + N * Fintype.card (ι k)) hy he hL
    (fun d g hg hd => h₂ K ι Ω y D e L N hy hL hN d g hg hd)
end PullRatiosAlgebraic
end GroundTheory.Heights₂.Heights.HilbertSamuel
