-- Prove2me | solution 1 for O3.log_exp_one_add_conditionBar_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:21.150386+00:00
-- url     : https://prove2.me/submissions/aed27714-490d-49ee-9b04-8784f6f012b5

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
import Theorems.hex_fb.hex_c5.Thm_O3_conditionBar_nonneg

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (P : AdmissibleInstance d p) :
    1 ≤ Real.log (Real.exp 1 + P.conditionBar) := by
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hle : Real.exp 1 ≤ Real.exp 1 + P.conditionBar := by
    linarith [conditionBar_nonneg P]
  calc
    1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
    _ ≤ Real.log (Real.exp 1 + P.conditionBar) :=
      Real.strictMonoOn_log.monotoneOn hpos
        (add_pos_of_pos_of_nonneg hpos (conditionBar_nonneg P)) hle
end O3
