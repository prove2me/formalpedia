-- Prove2me | solution 1 for DeGiorgi.localMoserBase_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:11.750175+00:00
-- url     : https://prove2.me/submissions/26aaea38-2ee7-4f92-ba9a-1dfdadbd2628

import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Theorems.hex_ff.hex_e5.Thm_DeGiorgi_one_le_C_Moser


set_option autoImplicit false
noncomputable section
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution (d : ℕ) [NeZero d] : 0 ≤ localMoserBase d := by
  unfold localMoserBase
  refine mul_nonneg (mul_nonneg ?_ ?_) ?_
  · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_Moser (d := d))
  · have hbase : 0 ≤ (d : ℝ) - 1 := by
      have hd_one : (1 : ℝ) ≤ d := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne d))
      nlinarith
    exact Real.rpow_nonneg hbase _
  · exact Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _
end DeGiorgi
