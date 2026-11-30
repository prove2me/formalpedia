-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.coeffB_bigPart_eq_zero_or
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:23:39.832848+00:00
-- url     : https://prove2.me/submissions/d74156c2-a783-4a7c-b9b8-328568893974

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Theorems.hex_f0.hex_ae.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_bigPart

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (θ : ℝ) (b : T.B) (n : ℤ) :
    T.coeffB (T.bigPart θ b) n = 0 ∨ θ ≤ ‖T.coeffB (T.bigPart θ b) n‖ := by
  rw [T.coeffB_bigPart]; split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr (not_lt.1 h)
end GroundTheory.PAdicHodge.TeichLift
