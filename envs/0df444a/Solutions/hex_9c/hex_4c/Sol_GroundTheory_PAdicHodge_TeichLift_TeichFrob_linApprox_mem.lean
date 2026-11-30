-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.linApprox_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:51:47.81097+00:00
-- url     : https://prove2.me/submissions/82104730-d430-4b3f-85c5-24beae2b8cee

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Theorems.hex_bc.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_linStep_mem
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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)
variable {F}
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution {α γ y : Γ} {r : ℕ → L → L}
    (hr : ∀ n e, T.red α * T.red F.u ^ n * r n e ^ p ^ F.a - T.red γ * r n e + e = 0) (n : ℕ) :
    α * F.φ (F.linApprox α γ y r n) - γ * F.linApprox α γ y r n - y ∈ Ideal.span {T.π ^ n} := by
  induction n with
  | zero => simp [linApprox]
  | succ n ih => exact F.linStep_mem ih (hr n _)
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
