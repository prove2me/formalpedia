-- Prove2me | solution 1 for LiCriterion.xi_order_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:17:22.878809+00:00
-- url     : https://prove2.me/submissions/46ff20d9-55d2-4924-8ad2-c2a99bf76126

import Definitions.hex_f9.hex_83.Def_Lc_LiCriterion_RHBridge
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Theorems.hex_0a.hex_2e.Thm_LiCriterion_XiGrowth_riemannXi_order_le_one


set_option autoImplicit false
open LiCriterion
open Complex
namespace LiCriterion
theorem _root_.solution : Hadamard.order riemannXi ≤ 1 :=
  XiGrowth.riemannXi_order_le_one
end LiCriterion
