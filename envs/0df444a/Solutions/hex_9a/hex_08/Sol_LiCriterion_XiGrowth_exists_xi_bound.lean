-- Prove2me | solution 1 for LiCriterion.XiGrowth.exists_xi_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:18.845979+00:00
-- url     : https://prove2.me/submissions/ce0ad627-6b20-4e30-9367-6e103a45f27d

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_7f.hex_09.Thm_LiCriterion_XiGrowth_exists_kernel_bound
import Theorems.hex_d6.hex_64.Thm_LiCriterion_XiGrowth_cst_pos
import Theorems.hex_e0.hex_ea.Thm_LiCriterion_XiGrowth_norm_riemannXi_le_exp

set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
    ‖riemannXi z‖ ≤ rexp (‖z‖ * (4 * Real.log ‖z‖ + K)) := by
  obtain ⟨C, p, hC, hp, hker⟩ := exists_kernel_bound
  refine ⟨max (Real.log (C * (1 + 2/p) + 1)) 0 + 2 + 4 * cst p, ?_, ?_⟩
  · have h1 : 0 ≤ max (Real.log (C * (1 + 2/p) + 1)) 0 := le_max_right _ _
    have h2 := (cst_pos p).le
    linarith
  · intro z hz
    exact norm_riemannXi_le_exp hC hp hker hz
end LiCriterion.XiGrowth
