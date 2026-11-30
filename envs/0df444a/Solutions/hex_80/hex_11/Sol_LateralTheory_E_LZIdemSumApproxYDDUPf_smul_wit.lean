-- Prove2me | solution 1 for LateralTheory.E.LZIdemSumApproxYDDUPf.smul_wit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:28:08.110043+00:00
-- url     : https://prove2.me/submissions/cef7db25-df7a-4e7d-8236-2a30f3e1f89e

import Definitions.hex_23.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApprox
import Definitions.hex_27.hex_39.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApproxYDDUPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LZIdemSumApproxYDDUPf
namespace LateralTheory.E.LZIdemSumApproxYDDUPf
theorem _root_.solution {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (I : Ideal R) (N : Submodule R M)
    {x : M} (hx : x ∈ I • N) :
    ∃ l : List (R × M), (∀ p ∈ l, p.1 ∈ I ∧ p.2 ∈ N) ∧ x = (l.map (fun p => p.1 • p.2)).sum := by
  refine Submodule.smul_induction_on (p := fun x => ∃ l : List (R × M), (∀ p ∈ l, p.1 ∈ I ∧ p.2 ∈ N) ∧
    x = (l.map (fun p => p.1 • p.2)).sum) hx ?_ ?_
  · intro a ha n hn
    exact ⟨[(a, n)], by simp [ha, hn], by simp⟩
  · rintro x y ⟨l1, h1, rfl⟩ ⟨l2, h2, rfl⟩
    refine ⟨l1 ++ l2, fun p hp => ?_, by simp⟩
    rcases List.mem_append.mp hp with h | h
    · exact h1 p h
    · exact h2 p h
end LateralTheory.E.LZIdemSumApproxYDDUPf
