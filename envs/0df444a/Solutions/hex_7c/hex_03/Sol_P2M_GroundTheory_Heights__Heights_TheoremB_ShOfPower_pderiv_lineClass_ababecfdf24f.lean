-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_ShOfPower_pderiv_lineClass_ababecfdf24f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:19:40.865095+00:00
-- url     : https://prove2.me/submissions/3b8b628a-b659-43ac-b665-41cefff2c3b8

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_1a.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShOfPower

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace ShOfPower
theorem _root_.solution (d : IndexData) (u : Idx d → ℚ) (p : Idx d) :
    pderiv p (lineClass d u) = C (-u p) := by
  classical
  unfold lineClass lamDotX
  rw [map_neg, map_sum]
  simp only [pderiv_C_mul]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [pderiv_X_of_ne hq]
  · simp
end ShOfPower
end GroundTheory.Heights₂.Heights.TheoremB
