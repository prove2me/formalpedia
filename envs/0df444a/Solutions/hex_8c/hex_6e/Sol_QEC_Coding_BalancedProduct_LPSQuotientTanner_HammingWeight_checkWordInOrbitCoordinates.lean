-- Prove2me | solution 1 for QEC.Coding.BalancedProduct.LPSQuotientTanner.HammingWeight_checkWordInOrbitCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T07:32:26.292304+00:00
-- url     : https://prove2.me/submissions/623b6261-fc6f-4d57-bec3-6d4c5bd24ba8

import Definitions.hex_af.hex_94.Def_QEC_Coding_BalancedProduct_Cyclic
import Definitions.hex_3d.hex_88.Def_QEC_Coding_BalancedProduct_CyclicLocality
import Definitions.hex_02.hex_47.Def_QEC_Coding_BalancedProduct_FreeOrbitCoordinates
import Definitions.hex_0a.hex_24.Def_QEC_Coding_BalancedProduct_LPSTannerExpansion
import Definitions.hex_5b.hex_17.Def_QEC_Coding_BalancedProduct_PKDistance
import Mathlib.Data.Fintype.EquivFin
import Definitions.hex_06.hex_46.Def_QEC_Coding_BalancedProduct_LPSQuotientTanner
import Theorems.hex_b0.hex_fd.Thm_QEC_Coding_BalancedProduct_PKDistance_HammingWeight_precomp_equiv


set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.LPSQuotientTanner
open Classical
open QEC.Coding
open QEC.Coding.BalancedProduct
open Cyclic FreeOrbitCoordinates LPSTanner LPSArithmetic LPSGraph
open PKDistance
namespace QEC.Coding.BalancedProduct.LPSQuotientTanner
theorem _root_.solution
    (q : ℕ) [Fact q.Prime]
    (y : Word (ZMod 2) (Check401 q)) :
    HammingWeight (checkWordInOrbitCoordinates q y) = HammingWeight y := by
  exact HammingWeight_precomp_equiv
    (freeOrbitEquiv (CyclicGroup q) (Check401 q)).symm y
end QEC.Coding.BalancedProduct.LPSQuotientTanner
