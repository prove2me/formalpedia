-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.lowIdx_const_of_mult_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:52:49.699659+00:00
-- url     : https://prove2.me/submissions/f0115634-eecb-408c-bec8-17a316d1bf60

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_f3.hex_c6.Thm_GroundTheory_PAdicHodge_TeichLift_sum_mult_breaksR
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : T.RobbaExt ρ0} (hx : x ≠ 0)
    (h : ∀ σ : ℝ, 0 < σ → σ < ρ0 → T.mult x σ = 0) {ρ ρ1 : ℝ} (hρ : 0 < ρ) (hρρ1 : ρ ≤ ρ1)
    (hρ1 : ρ1 < ρ0) : T.lowIdx x ρ = T.lowIdx x ρ1 := by
  have hs := T.sum_mult_breaksR hx hρ hρρ1 hρ1
  have h0 : ∑ σ ∈ (T.breaksR_finite hx hρ hρρ1 hρ1).toFinset, T.mult x σ = 0 :=
    Finset.sum_eq_zero fun σ hσ => by
      simp only [Set.Finite.mem_toFinset, breaksR, Set.mem_setOf_eq] at hσ
      exact h σ (hρ.trans_le hσ.1.1) (hσ.1.2.trans_lt hρ1)
  have hm1 := h ρ1 (hρ.trans_le hρρ1) hρ1
  rw [mult] at hm1
  rw [h0] at hs
  omega
end GroundTheory.PAdicHodge.TeichLift
