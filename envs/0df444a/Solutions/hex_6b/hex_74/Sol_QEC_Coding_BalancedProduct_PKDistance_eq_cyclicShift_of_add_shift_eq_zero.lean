-- Prove2me | solution 1 for QEC.Coding.BalancedProduct.PKDistance.eq_cyclicShift_of_add_shift_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T07:02:27.583246+00:00
-- url     : https://prove2.me/submissions/b13efd1d-ba07-4784-9250-2cf2022c285b

import Definitions.hex_79.hex_60.Def_QEC_Coding_BalancedProduct_HorizontalSubsystem
import Definitions.hex_46.hex_cc.Def_QEC_Coding_BalancedProduct_LiftedProductDuality
import Definitions.hex_48.hex_79.Def_QEC_Coding_BalancedProduct_TannerExpansion
import Definitions.hex_60.hex_fc.Def_QEC_Coding_CodeReduction_Classical_Distance
import Definitions.hex_19.hex_6a.Def_QEC_Coding_FiberBundle_CohomologyRepresentatives
import Definitions.hex_d5.hex_2d.Def_QEC_Coding_FiberBundle_HomologyRepresentatives
import Definitions.hex_5b.hex_17.Def_QEC_Coding_BalancedProduct_PKDistance
import Theorems.hex_fb.hex_24.Thm_QEC_Coding_BalancedProduct_PKDistance_binaryWord_add_self

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.PKDistance
open QEC.Coding
universe u v w
namespace QEC.Coding.BalancedProduct.PKDistance
theorem _root_.solution
    {I : Type u} {G : Type v} [Group G]
    (x : G) (z : Word (ZMod 2) (I × G))
    (hzero : z + cyclicShift x z = 0) :
    z = cyclicShift x z := by
  have hself := binaryWord_add_self (cyclicShift x z)
  calc
    z = z + 0 := by rw [add_zero]
    _ = z + (cyclicShift x z + cyclicShift x z) := by rw [hself]
    _ = (z + cyclicShift x z) + cyclicShift x z := by rw [add_assoc]
    _ = cyclicShift x z := by rw [hzero, zero_add]
end QEC.Coding.BalancedProduct.PKDistance
