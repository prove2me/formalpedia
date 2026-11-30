-- Prove2me | solution 1 for PI.HwUniqW.fix_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T09:53:06.765295+00:00
-- url     : https://prove2.me/submissions/68d57af0-a1f2-4d44-93a0-600dad0984ce

import Definitions.hex_b2.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_HpkMulMulHpkApply
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Theorems.hex_99.hex_6e.Thm_PI_HwUniqW_block_mk
import Theorems.hex_c1.hex_ae.Thm_PI_HwUniqW_ne_of_inB
import Theorems.hex_2f.hex_b9.Thm_PI_HwUniqW_blockW_in
import Theorems.hex_6c.hex_81.Thm_PI_HwUniqW_blockW_in_out
import Theorems.hex_f1.hex_a1.Thm_PI_HwUniqW_blockW_out
import Theorems.hex_9f.hex_d7.Thm_PI_HwUniqW_mem_UJset_allPos
import Theorems.hex_a3.hex_42.Thm_PI_HwUniqW_unitary_of_blockW_mem
import Theorems.hex_b7.hex_fb.Thm_PI_HwUniqW_fix_col
import Theorems.hex_67.hex_80.Thm_PI_HwUniqW_fix_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.HwUniqW
open PI.UpqRep
variable {k r : ℕ}
namespace PI.HwUniqW
theorem _root_.solution {m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hU : m ∈ UH (Hpk k r))
    (hm : FixEW k r m) : sub k r m ∈ UJset (allPos k) ∧ m = blockW k r (sub k r m) := by
  have hb : m = blockW k r (sub k r m) := by
    ext i j
    by_cases hj : InB k r j
    · by_cases hi : InB k r i
      · rw [blockW_in _ hi hj]
        show m i j = m (bl k r _) (bl k r _)
        rw [block_mk hi, block_mk hj]
      · rw [fix_row hU hm i j hi hj, blockW_out _ hi, if_neg (ne_of_inB hj hi).symm]
    · rw [fix_col hm j hj i]
      by_cases hi : InB k r i
      · rw [blockW_in_out _ hi hj, if_neg (ne_of_inB hi hj)]
      · rw [blockW_out _ hi]
  refine ⟨?_, hb⟩
  rw [mem_UJset_allPos]
  rw [hb] at hU
  exact unitary_of_blockW_mem hU
end PI.HwUniqW
