-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.finSum_gaussNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:43:26.646803+00:00
-- url     : https://prove2.me/submissions/c5fe631f-0d2a-4e7f-a24b-832fc1d5d238

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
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
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (a : ℕ → L) {Y : ℝ} (hY : 0 ≤ Y)
    (n : ℕ) (h : ∀ i < n, ‖a i‖ * ρ ^ i ≤ Y) :
    ConvergesAt (T.zcoeff (T.finSum a n)) ρ ∧ gaussNorm (T.zcoeff (T.finSum a n)) ρ ≤ Y := by
  have := T.gaussNorm_sum_terms_le (one_mem _) (by simp) hρ0 hρ1 a hY n fun m hm => by
    rw [mul_comm]; exact h m hm
  simpa [finSum] using this
end GroundTheory.PAdicHodge.TeichLift
