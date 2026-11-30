-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.red_matOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:09:09.969052+00:00
-- url     : https://prove2.me/submissions/efe93622-58a2-4976-9530-cdf2326083de

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_d8.hex_2d.Thm_GroundTheory_PAdicHodge_DMTeich_matOp_apply
import Theorems.hex_02.hex_be.Thm_GroundTheory_PAdicHodge_DMTeich_resOp_apply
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
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
variable {ι : Type*}
variable [Fintype ι]
variable {e : ℕ}
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution (A : Matrix ι ι Γ) {τ : Γ →+* Γ}
    (hτ : ∀ y, T.red (τ y) = T.red y ^ p ^ e) (x : ι → Γ) :
    redV T (matOp A τ x) = resOp T A e (redV T x) := by
  funext i
  simp only [redV, matOp_apply, resOp_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum,
    map_mul, hτ]
end GroundTheory.PAdicHodge.DMTeich
