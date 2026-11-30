-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.tendsto_zero_of_eventually_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:45:39.158693+00:00
-- url     : https://prove2.me/submissions/923502de-d739-40bb-b80d-ada659531973

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision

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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (h0 : ∀ x, 0 ≤ f x) (h : ∀ ε > 0, ∀ᶠ x in l, f x ≤ ε) : Tendsto f l (𝓝 0) :=
  tendsto_order.2 ⟨fun e he => Eventually.of_forall fun x => lt_of_lt_of_le he (h0 x),
    fun ε hε => (h (ε / 2) (half_pos hε)).mono fun x hx => hx.trans_lt (half_lt_self hε)⟩
end GroundTheory.PAdicHodge.Laurent
