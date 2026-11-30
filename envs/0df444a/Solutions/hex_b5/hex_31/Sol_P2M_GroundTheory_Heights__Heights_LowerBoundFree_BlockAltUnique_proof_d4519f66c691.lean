-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_proof_d4519f66c691
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:44:54.606838+00:00
-- url     : https://prove2.me/submissions/c567e397-693e-4125-b6b7-ffa658b6a577

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
import Theorems.hex_8d.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockInt_monomial_c895de096c94
import Theorems.hex_f0.hex_18.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockInt_add_417412d06a18
import Theorems.hex_06.hex_46.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_monomial_case_ac49795e3921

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
open BlockAltUnique
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace BlockAltUnique
theorem _root_.solution : BlockAltUnique.Statement := by
  intro Ψ _ _ N j hj L hL hdeg P
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have e : monomial u a = a • (monomial u 1 : RootPoly Ψ N) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    have hb : blockInt Ψ N j (monomial u a) = a * blockInt Ψ N j (monomial u 1) := by
      simp only [blockInt_monomial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> ring
    rw [hb, e, map_smul, smul_eq_mul, monomial_case Ψ N j hj L hL hdeg u]
    ring
  | add p q hp hq =>
    rw [map_add, blockInt_add, hp, hq, mul_add]
end BlockAltUnique
end GroundTheory.Heights₂.Heights.LowerBoundFree
