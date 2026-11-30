-- Prove2me | solution 1 for ThreeSumApsp.UpperPowPolylog.upperBigOPow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:47:45.394426+00:00
-- url     : https://prove2.me/submissions/a97f6340-55ff-42d1-ad3e-2e71a4f958ba

import Definitions.hex_fe.hex_5f.Def_Submission_ThreeSumApsp_Util_Asymptotics_PowLittleO
import Definitions.hex_d2.hex_fa.Def_Submission_ThreeSumApsp_Util_Asymptotics_UpperBounds
import Theorems.hex_fd.hex_00.Thm_ThreeSumApsp_IsBigOPow_upperBigOPow
import Theorems.hex_9f.hex_32.Thm_ThreeSumApsp_UpperBigOPow_mono_left
import Theorems.hex_ab.hex_3a.Thm_ThreeSumApsp_UpperPowPolylog_mono_left
import Theorems.hex_f6.hex_70.Thm_ThreeSumApsp_UpperPowPolylog_exists_isPowPolylog
import Theorems.hex_e5.hex_2b.Thm_ThreeSumApsp_Dominated_mono_left
import Theorems.hex_28.hex_c5.Thm_ThreeSumApsp_IsBigOPow_mono_left
import Theorems.hex_30.hex_c2.Thm_ThreeSumApsp_IsPowLittleO_isBigOPow
import Theorems.hex_b6.hex_de.Thm_ThreeSumApsp_IsPowPolylog_isBigOPow
import Theorems.hex_c5.hex_a3.Thm_ThreeSumApsp_IsPowPolylog_mono_left


set_option autoImplicit false
section
open Filter Asymptotics
open ThreeSumApsp
variable {f f' g : ℕ → ℝ} {a b : ℝ}
open ThreeSumApsp.UpperPowPolylog
namespace ThreeSumApsp.UpperPowPolylog
theorem _root_.solution (h : UpperPowPolylog f a) (hab : a < b) : UpperBigOPow f b := by
  obtain ⟨g, -, hg, hfg⟩ := h.exists_isPowPolylog
  exact (hg.isBigOPow hab).upperBigOPow.mono_left hfg
end ThreeSumApsp.UpperPowPolylog
