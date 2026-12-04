-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FrobeniusLift.spreadSeq_q_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:47:00.405944+00:00
-- url     : https://prove2.me/submissions/2ce553c5-6ef3-490a-a80e-0dc9f35699d4

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Theorems.hex_9c.hex_a0.Thm_GroundTheory_PAdicHodge_FrobeniusLift_q_mul_injective
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.FrobeniusLift
variable {F : FrobeniusLift K}
variable {ρ : ℝ}
namespace GroundTheory.PAdicHodge.FrobeniusLift
theorem _root_.solution (f : ℤ → K) (n : ℤ) : F.spreadSeq f ((F.q : ℤ) * n) = F.σ (f n) := by
  unfold spreadSeq
  rw [tsum_eq_single n fun n' hn' => by
    have : (F.q : ℤ) * n ≠ (F.q : ℤ) * n' := fun h => hn' (q_mul_injective h).symm
    simp [this]]
  simp
end GroundTheory.PAdicHodge.FrobeniusLift
