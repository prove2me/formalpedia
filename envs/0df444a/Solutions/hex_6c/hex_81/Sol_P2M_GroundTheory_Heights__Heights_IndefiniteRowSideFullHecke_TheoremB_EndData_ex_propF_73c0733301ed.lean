-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_EndData_ex_propF_73c0733301ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:32.851664+00:00
-- url     : https://prove2.me/submissions/5fb2dd42-e24f-40fa-a64b-327dc9984991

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
namespace EndData
theorem _root_.solution : EndData.ex.PropF 1 := by
  intro τ Q _ _
  have h3 : (0 : ℝ) ≤ Real.log (1 * 3) := Real.log_nonneg (by norm_num)
  simp only [EndData.ex, LinearMap.zero_apply, abs_zero]
  have : (0 : ℝ) ≤ 4 * (Shape.ex.N : ℝ) * (Real.log (1 * 3) + 1) := by positivity
  linarith
end EndData
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
