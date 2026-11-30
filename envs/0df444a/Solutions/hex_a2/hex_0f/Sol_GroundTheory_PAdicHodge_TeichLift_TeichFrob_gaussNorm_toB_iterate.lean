-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.gaussNorm_toB_iterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:45:48.609178+00:00
-- url     : https://prove2.me/submissions/1a0e8fd9-7bac-47bb-b895-edba7c1281b5

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Theorems.hex_c7.hex_fc.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_coeffB_toB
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
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution {z : T.B} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hz : ConvergesAt (T.coeffB z) σ) (k : ℕ) :
    ConvergesAt (T.coeffB ((⇑F.toB)^[k] z)) (σ ^ (p ^ F.a) ^ k) ∧
      gaussNorm (T.coeffB ((⇑F.toB)^[k] z)) (σ ^ (p ^ F.a) ^ k) =
        gaussNorm (T.coeffB z) σ ^ (p ^ F.a) ^ k := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    have hk0 : 0 < σ ^ (p ^ F.a) ^ k := pow_pos hσ0 _
    have hk1 : σ ^ (p ^ F.a) ^ k < 1 := pow_lt_one₀ hσ0.le hσ1 (pow_pos F.q_pos k).ne'
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    refine ⟨(F.convergesAt_coeffB_toB_iff hk0 hk1 _).2 ih.1, ?_⟩
    rw [F.gaussNorm_coeffB_toB hk0 hk1 ih.1, ih.2, ← pow_mul]
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
