-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.LocOpA.local_spherical_function_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:15:04.824921+00:00
-- url     : https://prove2.me/submissions/3c476096-10c9-4e33-81c8-449306ee735f

import Mathlib
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
import Definitions.hex_69.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpB
import Theorems.hex_d8.hex_c9.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_det_first_block_ne_zero_group
import Theorems.hex_6f.hex_f2.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_det_second_cayley_block_ne
import Theorems.hex_06.hex_c1.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_inG_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.LocOpA
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.LocOpA
theorem _root_.solution (p q : ℤ) (g : GR n) : f0 p q (mR g) ≠ 0 := by
  unfold f0
  exact mul_ne_zero (zpow_ne_zero _ (det_first_block_ne_zero_group (inG_of g))) (zpow_ne_zero _ (det_second_cayley_block_ne (inG_of g)))
end PositivityTheory.Rg.Sw.AbsSt.LocOpA
