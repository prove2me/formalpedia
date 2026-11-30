-- Prove2me | solution 1 for LiCriterion.xi_genus_one_of_hadamard_order_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:14.221214+00:00
-- url     : https://prove2.me/submissions/c4a19795-8d6f-4d66-bc50-84a830534aff

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_07.hex_7c.Def_Lc_LiCriterion_HadamardSummabilityBridge
import Theorems.hex_77.hex_f1.Thm_LiCriterion_xi_weighted_genus_one_of_hadamard_order_one
import Theorems.hex_5d.hex_51.Thm_LiCriterion_genus_one_of_weighted_genus


set_option autoImplicit false
open Complex
open scoped Topology
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hfinite : Hadamard.hasFiniteOrder riemannXi)
    (horder : Hadamard.order riemannXi ≤ 1) :
    Summable (fun (ρ : NontrivialZero) => (1 : ℝ) / ‖ρ.val‖ ^ 2) := by
  exact genus_one_of_weighted_genus (xi_weighted_genus_one_of_hadamard_order_one hfinite horder)
end LiCriterion
