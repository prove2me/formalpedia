-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.norm_sum_sharp_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:50:27.609655+00:00
-- url     : https://prove2.me/submissions/2ce762b3-43af-4bc0-b629-d5e12cbb733c

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Theorems.hex_a1.hex_00.Thm_GroundTheory_PAdicHodge_TeichLift_norm_sharp_add_sub_le
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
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
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ι : Type*} (s : Finset ι) (a : ι → L) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i ∈ s, ‖a i‖ ≤ M) :
    ‖∑ i ∈ s, T.ptSharp hξ (a i) - T.ptSharp hξ (∑ i ∈ s, a i)‖ ≤ T.ptRad ξ * M := by
  classical
  have hr0 := T.ptRad_pos' hξ
  suffices H : ‖∑ i ∈ s, a i‖ ≤ M ∧
      ‖∑ i ∈ s, T.ptSharp hξ (a i) - T.ptSharp hξ (∑ i ∈ s, a i)‖ ≤ T.ptRad ξ * M from H.2
  induction s using Finset.induction_on with
  | empty => simp [hM0, mul_nonneg hr0.le hM0]
  | insert i s hi ih =>
    have ih' := ih fun j hj => hM j (Finset.mem_insert_of_mem hj)
    have hai := hM i (Finset.mem_insert_self i s)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hai ih'.1), ?_⟩
    have e : T.ptSharp hξ (a i) + ∑ j ∈ s, T.ptSharp hξ (a j) - T.ptSharp hξ (a i + ∑ j ∈ s, a j) =
        (∑ j ∈ s, T.ptSharp hξ (a j) - T.ptSharp hξ (∑ j ∈ s, a j)) +
        (T.ptSharp hξ (a i) + T.ptSharp hξ (∑ j ∈ s, a j) - T.ptSharp hξ (a i + ∑ j ∈ s, a j)) := by
      ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih'.2 ?_)
    exact (T.norm_sharp_add_sub_le hξ _ _).trans
      (mul_le_mul_of_nonneg_left (max_le hai ih'.1) hr0.le)
end GroundTheory.PAdicHodge.TeichLift
