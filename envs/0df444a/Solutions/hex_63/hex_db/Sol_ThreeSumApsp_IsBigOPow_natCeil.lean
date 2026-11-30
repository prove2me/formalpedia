-- Prove2me | solution 1 for ThreeSumApsp.IsBigOPow.natCeil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:16:20.830057+00:00
-- url     : https://prove2.me/submissions/d458fc13-43c2-42b5-8481-c50cb7a2c1b1

import Definitions.hex_e2.hex_bb.Def_Submission_PaperStatements
import Definitions.hex_a3.hex_5f.Def_Submission_ThreeSumApsp_Util_Asymptotics_Dominated
import Definitions.hex_d6.hex_e7.Def_Submission_ThreeSumApsp_Util_Asymptotics_Powers
import Definitions.hex_1b.hex_76.Def_Submission_ThreeSumApsp_Util_Log
import Definitions.hex_72.hex_8b.Def_Submission_ThreeSumApsp_Util_Asymptotics_PowPolylog
import Theorems.hex_66.hex_f5.Thm_ThreeSumApsp_isBigOPow_const
import Theorems.hex_0b.hex_81.Thm_ThreeSumApsp_IsBigOPow_mono_left_of_nonneg
import Theorems.hex_23.hex_db.Thm_ThreeSumApsp_IsBigOPow_mono
import Theorems.hex_67.hex_78.Thm_ThreeSumApsp_IsBigOPow_add
import Theorems.hex_1f.hex_b9.Thm_ThreeSumApsp_IsBigOPow_abs
import Theorems.hex_f5.hex_73.Thm_ThreeSumApsp_Dominated_add
import Theorems.hex_91.hex_d5.Thm_ThreeSumApsp_Dominated_trans


set_option autoImplicit false
section
open Filter Asymptotics
open ThreeSumApsp
variable {f g : ℕ → ℝ} {a b : ℝ}
namespace ThreeSumApsp
namespace IsBigOPow
theorem _root_.solution (hf : IsBigOPow f a) (ha : 0 ≤ a) :
    IsBigOPow (fun n => (⌈f n⌉₊ : ℝ)) a := by
  refine (hf.abs.add ((isBigOPow_const 1).mono ha)).mono_left_of_nonneg
    (Eventually.of_forall fun n => Nat.cast_nonneg _) (Eventually.of_forall fun n => ?_)
  obtain hneg | hpos := le_or_gt (f n) 0
  · rw [Nat.ceil_eq_zero.2 hneg, Nat.cast_zero]
    positivity
  · exact (Nat.ceil_lt_add_one hpos.le).le.trans (add_le_add_left (le_abs_self _) 1)
end IsBigOPow
end ThreeSumApsp
