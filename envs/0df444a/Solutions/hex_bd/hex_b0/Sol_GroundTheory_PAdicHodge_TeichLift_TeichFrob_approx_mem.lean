-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.approx_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:37:45.605379+00:00
-- url     : https://prove2.me/submissions/c39cdfce-6ac4-49b2-8b01-02f14756b193

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Theorems.hex_ea.hex_09.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_step_mem
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Polynomial Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
variable {F}
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution {w : Γ} {r : ℕ → L → L}
    (hr : ∀ n e, T.red F.u ^ n * r n e ^ p ^ F.a - T.red w * r n e + e = 0) (n : ℕ) :
    F.φ (F.approx w r n) - w * F.approx w r n ∈ Ideal.span {T.π ^ n} := by
  induction n with
  | zero => simp [approx]
  | succ n ih => exact F.step_mem ih (hr n _)
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
