-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_HostPrimes_ex_good_inert_8ab40b0de32e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:18.060857+00:00
-- url     : https://prove2.me/submissions/19fbde69-b700-456b-b229-6037ad6a79b9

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
namespace HostPrimes
theorem _root_.solution : HostPrimes.ex.good 3 ∧ HostPrimes.ex.splits 3 = false := by
  refine ⟨⟨by norm_num, by decide⟩, by decide⟩
end HostPrimes
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
