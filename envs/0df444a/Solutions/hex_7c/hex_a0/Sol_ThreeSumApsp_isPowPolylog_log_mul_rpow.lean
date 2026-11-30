-- Prove2me | solution 1 for ThreeSumApsp.isPowPolylog_log_mul_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:07:02.337027+00:00
-- url     : https://prove2.me/submissions/29895b60-57e2-4f8e-99fe-c0a04fab9b32

import Definitions.hex_e2.hex_bb.Def_Submission_PaperStatements
import Definitions.hex_a3.hex_5f.Def_Submission_ThreeSumApsp_Util_Asymptotics_Dominated
import Definitions.hex_d6.hex_e7.Def_Submission_ThreeSumApsp_Util_Asymptotics_Powers
import Definitions.hex_1b.hex_76.Def_Submission_ThreeSumApsp_Util_Log
import Definitions.hex_72.hex_8b.Def_Submission_ThreeSumApsp_Util_Asymptotics_PowPolylog
import Theorems.hex_67.hex_78.Thm_ThreeSumApsp_IsBigOPow_add
import Theorems.hex_45.hex_3e.Thm_ThreeSumApsp_IsBigOPow_const_mul
import Theorems.hex_e5.hex_66.Thm_ThreeSumApsp_isPowPolylog_log
import Theorems.hex_22.hex_6b.Thm_ThreeSumApsp_isPowPolylog_const
import Theorems.hex_1f.hex_13.Thm_ThreeSumApsp_IsPowPolylog_add
import Theorems.hex_13.hex_a9.Thm_ThreeSumApsp_IsPowPolylog_const_mul
import Theorems.hex_a8.hex_69.Thm_ThreeSumApsp_IsPowPolylog_congr
import Theorems.hex_f5.hex_73.Thm_ThreeSumApsp_Dominated_add
import Theorems.hex_27.hex_02.Thm_ThreeSumApsp_Dominated_congr
import Theorems.hex_81.hex_0c.Thm_ThreeSumApsp_Dominated_const_mul


set_option autoImplicit false
section
open Filter Asymptotics
open ThreeSumApsp
variable {f g : ℕ → ℝ} {a b : ℝ}
namespace ThreeSumApsp
theorem _root_.solution (c κ : ℝ) :
    IsPowPolylog (fun n : ℕ => Real.log (c * (n : ℝ) ^ κ)) 0 := by
  obtain rfl | hc := eq_or_ne c 0
  · simpa only [zero_mul, Real.log_zero] using isPowPolylog_const 0
  · refine ((isPowPolylog_const (Real.log c)).add (isPowPolylog_log.const_mul κ)).congr ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [Real.log_mul hc (Real.rpow_pos_of_pos hpos κ).ne', Real.log_rpow hpos]
end ThreeSumApsp
