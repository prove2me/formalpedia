-- Prove2me | solution 1 for GlobalTheory.Hk.sum_range_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:27:41.968101+00:00
-- url     : https://prove2.me/submissions/94009843-3e67-4266-8048-1b9f41b8e0fc

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_ca.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixConjMemGamma1InterGamma0Level
import Definitions.hex_b0.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitCommDiamondOperatorOfMatriStatement
import Definitions.hex_e3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumRangeMulEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk
namespace GlobalTheory.Hk
theorem _root_.solution (h : ℕ → ℂ) (q r : ℕ) :
    ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range q, h (j + q * i) = ∑ m ∈ Finset.range (q * r), h m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_comm]
end GlobalTheory.Hk
