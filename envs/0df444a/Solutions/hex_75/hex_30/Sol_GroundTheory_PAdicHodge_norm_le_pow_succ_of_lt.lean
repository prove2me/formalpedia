-- Prove2me | solution 1 for GroundTheory.PAdicHodge.norm_le_pow_succ_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:43.689547+00:00
-- url     : https://prove2.me/submissions/ee2f631e-6309-47fe-ba4f-5829ac99d3a9

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Theorems.hex_35.hex_37.Thm_GroundTheory_PAdicHodge_exists_norm_eq_pow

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
open IsLocalRing WittVector Ideal
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable [IsDiscreteValuationRing (normInteger K)]
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
namespace GroundTheory.PAdicHodge
theorem _root_.solution {x : normInteger K} {n : ℕ} (h : ‖(x : K)‖ < ‖(ϖ : K)‖ ^ n) :
    ‖(x : K)‖ ≤ ‖(ϖ : K)‖ ^ (n + 1) := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨m, hm⟩ := exists_norm_eq_pow hϖ hx
  rw [hm] at h ⊢
  have h1 := norm_unif_lt_one hϖ
  have h0 := norm_unif_pos hϖ
  have : n < m := by
    by_contra hnm
    replace hnm := not_lt.1 hnm
    exact absurd h (not_lt.2 (pow_le_pow_of_le_one h0.le h1.le hnm))
  exact pow_le_pow_of_le_one h0.le h1.le this
end GroundTheory.PAdicHodge
