-- Prove2me | solution 1 for O3.belowWeight_eq_one_sub_tau_mul_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:49:27.453992+00:00
-- url     : https://prove2.me/submissions/8384d7b9-2cee-41a0-8881-bd0b3aff1ebe

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Theorems.hex_aa.hex_9b.Thm_O3_belowWeight_succ


set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {M tau : ℝ} (htau : tau ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    belowWeight M tau k =
      (1 - tau) * belowWeight M tau (k + 1) := by
  rw [belowWeight_succ hk]
  have hden : 1 - tau ≠ 0 := sub_ne_zero.mpr (Ne.symm htau)
  field_simp [hden]
end O3
