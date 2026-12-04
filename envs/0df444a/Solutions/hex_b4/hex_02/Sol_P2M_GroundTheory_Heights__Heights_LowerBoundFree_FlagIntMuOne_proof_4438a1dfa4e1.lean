-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_proof_4438a1dfa4e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:05:23.427275+00:00
-- url     : https://prove2.me/submissions/0af4412e-b322-443b-8375-dd62b5381001

import Mathlib
import Definitions.hex_9e.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuOne
import Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet
import Definitions.hex_61.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneCoeff
import Definitions.hex_2a.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOne
import Theorems.hex_f2.hex_27.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_coeff_muPow_rhoBlock_b7e37d4ed2e2
import Theorems.hex_cd.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_flagMat_41d3cf7a547b
import Theorems.hex_9f.hex_76.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_flagInt_unit_eq_41f9f1b2110c
import Theorems.hex_67.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_prod_factorial_div_comm_25c3c0241b2e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial FlagIntMuOne
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace FlagIntMuOne
theorem _root_.solution : FlagIntMuOne.Statement := by
  intro N j hjN
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjN
  rw [Nat.add_sub_cancel_left, flagInt_unit_eq]
  simp_rw [coeff_muPow_rhoBlock]
  have hdet : (flagMat j m).det =
      ∑ σ : Equiv.Perm (Fin (j + m)), ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, flagMat j m i (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  calc ∑ σ : Equiv.Perm (Fin (j + m)),
        ((Equiv.Perm.sign σ : ℤ) : ℚ) * (((j * m).factorial : ℚ) * ∏ i, flagMat j m i (σ i))
      = ((j * m).factorial : ℚ) * (flagMat j m).det := by
        rw [hdet, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        ring
    _ = (-1) ^ (j * m) * grassDeg j m := by
        rw [det_flagMat, prod_factorial_div_comm, grassDeg]
        ring
end FlagIntMuOne
end GroundTheory.Heights₂.Heights.LowerBoundFree
