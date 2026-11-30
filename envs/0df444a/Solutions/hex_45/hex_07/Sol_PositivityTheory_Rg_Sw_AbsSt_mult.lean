-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:35:55.872343+00:00
-- url     : https://prove2.me/submissions/a9c34018-11a1-48b8-8bd3-82bfe33ceb06

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_b4.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_NormDetFirstBlockCompact
import Theorems.hex_d7.hex_82.Thm_PositivityTheory_Rg_Sw_AbsSt_mR_mul
import Theorems.hex_7e.hex_07.Thm_PositivityTheory_Rg_Sw_AbsSt_first_block_mul_compact
import Theorems.hex_9c.hex_8a.Thm_PositivityTheory_Rg_Sw_AbsSt_second_block_mul_compact
import Theorems.hex_f0.hex_93.Thm_PositivityTheory_Rg_Sw_AbsSt_norm_det_first_block_compact
import Theorems.hex_f9.hex_82.Thm_PositivityTheory_Rg_Sw_AbsSt_first_block_upper_mul
import Theorems.hex_9e.hex_c2.Thm_PositivityTheory_Rg_Sw_AbsSt_second_block_upper_mul
import Theorems.hex_f1.hex_0d.Thm_PositivityTheory_Rg_Sw_AbsSt_first_block_of_upper
import Theorems.hex_d8.hex_17.Thm_PositivityTheory_Rg_Sw_AbsSt_second_block_of_upper

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution : Mult := by
  intro n p q e
  constructor
  · intro g k hk
    constructor
    · unfold F0 f0
      rw [mR_mul, first_block_mul_compact _ hk, second_block_mul_compact _ hk, det_mul, det_mul, det_mul, mul_zpow, mul_zpow, mul_zpow]
      ring
    · unfold hLoc
      rw [mR_mul, first_block_mul_compact _ hk, det_mul, norm_mul, norm_det_first_block_compact hk, mul_one]
  · intro y g hy
    constructor
    · unfold F0 f0
      rw [mR_mul, first_block_upper_mul y _ hy, second_block_upper_mul y _ hy, first_block_of_upper y hy, second_block_of_upper y hy, det_mul, det_mul, det_mul,
        mul_zpow, mul_zpow, mul_zpow]
      ring
    · unfold hLoc
      rw [mR_mul, first_block_upper_mul y _ hy, first_block_of_upper y hy, det_mul, norm_mul, mul_pow, mul_inv]
end PositivityTheory.Rg.Sw.AbsSt
