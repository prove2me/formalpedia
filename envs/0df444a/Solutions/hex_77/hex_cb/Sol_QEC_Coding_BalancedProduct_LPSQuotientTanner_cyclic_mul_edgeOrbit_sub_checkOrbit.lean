-- Prove2me | solution 1 for QEC.Coding.BalancedProduct.LPSQuotientTanner.cyclic_mul_edgeOrbit_sub_checkOrbit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T07:55:00.132264+00:00
-- url     : https://prove2.me/submissions/c85f7754-0124-47d6-9405-ae518b017996

import Definitions.hex_af.hex_94.Def_QEC_Coding_BalancedProduct_Cyclic
import Definitions.hex_3d.hex_88.Def_QEC_Coding_BalancedProduct_CyclicLocality
import Definitions.hex_02.hex_47.Def_QEC_Coding_BalancedProduct_FreeOrbitCoordinates
import Definitions.hex_0a.hex_24.Def_QEC_Coding_BalancedProduct_LPSTannerExpansion
import Definitions.hex_5b.hex_17.Def_QEC_Coding_BalancedProduct_PKDistance
import Mathlib.Data.Fintype.EquivFin
import Definitions.hex_06.hex_46.Def_QEC_Coding_BalancedProduct_LPSQuotientTanner
import Theorems.hex_c6.hex_73.Thm_QEC_Coding_BalancedProduct_LPSQuotientTanner_card_edge401_eq_cyclic_mul_edgeOrbit
import Theorems.hex_22.hex_e5.Thm_QEC_Coding_BalancedProduct_LPSQuotientTanner_card_check401_eq_cyclic_mul_checkOrbit
import Theorems.hex_b7.hex_3c.Thm_QEC_Coding_BalancedProduct_LPSTannerExpansion_card_check401_eq
import Theorems.hex_8c.hex_fc.Thm_QEC_Coding_BalancedProduct_LPSTannerExpansion_card_edge401_eq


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
    (hq40 : 40 < q)
    (hq : legendreSym q 401 = -1) :
    q * (Fintype.card (EdgeOrbit401 q hq) -
        Fintype.card (CheckOrbit401 q)) =
      Fintype.card (Vertex401 q) := by
  rw [Nat.mul_sub_left_distrib,
    ← card_edge401_eq_cyclic_mul_edgeOrbit q hq,
    ← card_check401_eq_cyclic_mul_checkOrbit q,
    LPSTannerExpansion.card_edge401_eq q hq40 hq,
    LPSTannerExpansion.card_check401_eq q]
  omega
end QEC.Coding.BalancedProduct.LPSQuotientTanner
