-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_Shape_exWeight_hyp_18cf33055972
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:28.831359+00:00
-- url     : https://prove2.me/submissions/36760db1-1d1a-4ce4-a69e-60f6f448cd77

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
theorem _root_.solution : Shape.ex.WeightHyp Shape.exWeight 1 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro τ a b hab
    have ha : (a : ℕ) = 0 := by
      have : (b : ℕ) < 2 := b.isLt
      have : (a : ℕ) < (b : ℕ) := hab
      omega
    have hb : (b : ℕ) ≠ 0 := by
      have : (a : ℕ) < (b : ℕ) := hab
      omega
    simp [Shape.exWeight, ha, hb]
  · intro τ
    simp [Shape.gapAt, Shape.exWeight, Shape.ex]
  · intro τ i hi l hl
    rw [show Shape.ex.small = Shape.ex.top from if_pos (by decide)] at hi
    have hi' : (i : ℕ) < 1 := (Finset.mem_filter.mp hi).2
    have hi0 : (i : ℕ) = 0 := by omega
    have hl0 : (l : ℕ) ≠ 0 := by
      intro h; exact hl (Fin.ext (by omega))
    simp [Shape.exWeight, hi0, hl0]
end Shape
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
