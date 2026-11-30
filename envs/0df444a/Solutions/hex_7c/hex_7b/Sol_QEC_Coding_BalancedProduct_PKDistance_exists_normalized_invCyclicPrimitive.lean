-- Prove2me | solution 1 for QEC.Coding.BalancedProduct.PKDistance.exists_normalized_invCyclicPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T07:22:06.821685+00:00
-- url     : https://prove2.me/submissions/24aca1d5-1b36-4281-8a5f-fc76d3322c9e

import Definitions.hex_79.hex_60.Def_QEC_Coding_BalancedProduct_HorizontalSubsystem
import Definitions.hex_46.hex_cc.Def_QEC_Coding_BalancedProduct_LiftedProductDuality
import Definitions.hex_48.hex_79.Def_QEC_Coding_BalancedProduct_TannerExpansion
import Definitions.hex_60.hex_fc.Def_QEC_Coding_CodeReduction_Classical_Distance
import Definitions.hex_19.hex_6a.Def_QEC_Coding_FiberBundle_CohomologyRepresentatives
import Definitions.hex_d5.hex_2d.Def_QEC_Coding_FiberBundle_HomologyRepresentatives
import Definitions.hex_5b.hex_17.Def_QEC_Coding_BalancedProduct_PKDistance
import Theorems.hex_0d.hex_d1.Thm_QEC_Coding_BalancedProduct_PKDistance_fibreWeight_cyclicShift
import Theorems.hex_c4.hex_29.Thm_QEC_Coding_BalancedProduct_PKDistance_cyclicShift_one
import Theorems.hex_45.hex_1a.Thm_QEC_Coding_BalancedProduct_PKDistance_cyclicShift_cyclicShift
import Theorems.hex_92.hex_3b.Thm_QEC_Coding_BalancedProduct_PKDistance_exists_normalized_cyclicPrimitive

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.PKDistance
open QEC.Coding
universe u v w
namespace QEC.Coding.BalancedProduct.PKDistance
theorem _root_.solution
    {I : Type u} (q : Nat) [NeZero q] (hq : 2 ≤ q)
    (z : Word (ZMod 2) (I × Cyclic.CyclicGroup q))
    (hzero : fibreSum z = 0) :
    ∃ h : Word (ZMod 2) (I × Cyclic.CyclicGroup q),
      z = h + cyclicShift ((Cyclic.cyclicGenerator q)⁻¹) h ∧
      ∀ i, 2 * fibreWeight h i ≤ q := by
  obtain ⟨h, hz, hhalf⟩ := exists_normalized_cyclicPrimitive q hq z hzero
  refine ⟨cyclicShift (Cyclic.cyclicGenerator q) h, ?_, ?_⟩
  · rw [cyclicShift_cyclicShift, mul_inv_cancel, cyclicShift_one, add_comm]
    exact hz
  · intro i
    rw [fibreWeight_cyclicShift]
    exact hhalf i
end QEC.Coding.BalancedProduct.PKDistance
