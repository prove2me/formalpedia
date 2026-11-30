-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_Shape_exWeight_rat_3b43a101f1b6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:30.102603+00:00
-- url     : https://prove2.me/submissions/dce3b8e1-f628-4f3c-9c69-5b1dab4fba18

import Mathlib
import Definitions.hex_f3.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_ExampleLimitPolynomialHypothesis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial Filter Topology
open scoped Classical
noncomputable section
open Shape
open EndData HostPrimes LimitData
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
namespace Shape
theorem _root_.solution : ∀ v, ∃ q : ℚ, Shape.exWeight v = q := by
  intro v
  by_cases h : (v.2 : ℕ) = 0
  · exact ⟨1, by simp [Shape.exWeight, h]⟩
  · exact ⟨0, by simp [Shape.exWeight, h]⟩
end Shape
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
