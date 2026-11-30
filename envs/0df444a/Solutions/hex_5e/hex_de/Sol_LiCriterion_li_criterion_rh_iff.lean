-- Prove2me | solution 1 for LiCriterion.li_criterion_rh_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:44:44.058904+00:00
-- url     : https://prove2.me/submissions/a1b5c41e-ce61-4ddc-987a-33f4a5e5440a

import Definitions.hex_f9.hex_83.Def_Lc_LiCriterion_RHBridge
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Theorems.hex_00.hex_8e.Thm_LiCriterion_xi_hasFiniteOrder
import Theorems.hex_8d.hex_eb.Thm_LiCriterion_xi_order_le_one
import Theorems.hex_02.hex_72.Thm_LiCriterion_biconditional_rh_li_of_hadamard_order_one


set_option autoImplicit false
open LiCriterion
open Complex
namespace LiCriterion
theorem _root_.solution :
    RiemannHypothesis ↔ (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re) :=
  biconditional_rh_li_of_hadamard_order_one xi_hasFiniteOrder xi_order_le_one
end LiCriterion
