-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.convergesAt_outQuot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:44:45.540314+00:00
-- url     : https://prove2.me/submissions/36f658be-eed8-4f0d-877a-8fea673b8d8e

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_9c.hex_73.Thm_GroundTheory_PAdicHodge_Laurent_outDiv_fst_support
import Theorems.hex_92.hex_5b.Thm_GroundTheory_PAdicHodge_Laurent_tendsto_zero_of_eventually_le
import Theorems.hex_84.hex_06.Thm_GroundTheory_PAdicHodge_Laurent_norm_outDiv_fst_le
import Theorems.hex_c3.hex_49.Thm_GroundTheory_PAdicHodge_Laurent_outQuot_support
import Theorems.hex_e8.hex_a9.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_bddAbove
import Theorems.hex_c9.hex_98.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_finite_le
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one


attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev

set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {P : ℤ → K} {L H : ℤ} {τ : ℝ}
variable {h : ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hτ : 0 < τ) (hPH : P H ≠ 0)
    (hout : ∀ i, ‖P i‖ * τ ^ i ≤ ‖P H‖ * τ ^ H) (hh : ConvergesAt h τ) :
    ConvergesAt (outQuot P H h) τ := by
  have hPH' : 0 < ‖P H‖ := norm_pos_iff.2 hPH
  set c := ‖P H‖ * τ ^ H with hc_def
  have hc : 0 < c := by positivity
  refine tendsto_zero_of_eventually_le (fun j => by positivity) fun ε hε => ?_
  obtain ⟨B, hB⟩ := (hh.finite_le (mul_pos hε hc)).bddAbove
  refine Filter.eventually_cofinite.2 ((Set.finite_Icc 0 (B - H)).subset fun j hj => ?_)
  simp only [Set.mem_setOf_eq, not_le] at hj
  simp only [Set.mem_Icc]
  by_contra hout'
  rcases lt_or_ge j 0 with hj0 | hj0
  · rw [outQuot_support j hj0, norm_zero, zero_mul] at hj; linarith
  have hjB : B - H < j := by omega
  have hbound : ‖outQuot P H h j‖ * τ ^ j * c ≤ ε * c := by
    rw [mul_assoc, ← le_div_iff₀ (by positivity)]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
    by_cases hk : (k : ℤ) < j
    · rw [outDiv_fst_support k j (Or.inr hk), mul_zero, norm_zero]; positivity
    · refine (norm_outDiv_fst_le hτ hPH hout k j).trans
        (div_le_div_of_nonneg_right ?_ (by positivity))
      by_contra hlt
      have := hB (show H + (k : ℤ) ∈ {n | ε * c ≤ ‖h n‖ * τ ^ n} from (not_le.1 hlt).le)
      omega
  have := le_of_mul_le_mul_right hbound hc
  linarith
end GroundTheory.PAdicHodge.Laurent
