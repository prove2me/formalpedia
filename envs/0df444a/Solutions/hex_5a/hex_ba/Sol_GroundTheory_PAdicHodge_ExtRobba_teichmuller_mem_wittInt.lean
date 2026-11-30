-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.teichmuller_mem_wittInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:58:44.387325+00:00
-- url     : https://prove2.me/submissions/1f7c2509-6e98-4f86-881e-457219aba21d

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_ec.hex_40.Thm_GroundTheory_PAdicHodge_ExtRobba_mem_wittInt_iff
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable (p : ℕ) [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution {a : L} (ha : ‖a‖ ≤ 1) : teichmuller p a ∈ wittInt p := by
  rw [mem_wittInt_iff]
  intro n
  cases n with
  | zero => simpa using ha
  | succ n => simp [teichmuller_coeff_pos]
end GroundTheory.PAdicHodge.ExtRobba
