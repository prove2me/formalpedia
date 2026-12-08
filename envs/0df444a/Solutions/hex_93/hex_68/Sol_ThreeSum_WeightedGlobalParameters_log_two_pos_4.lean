-- Prove2me | solution 4 for ThreeSum.WeightedGlobalParameters.log_two_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:58:52.496088+00:00
-- url     : https://prove2.me/submissions/05c90984-c0d9-4096-83e3-ce03940a4dc7

import Definitions.hex_5e.hex_37.Def_Submission_Weighted_Parameters
import Definitions.hex_cb.hex_a3.Def_Submission_ThreeSum_BinomialEntropy
import Definitions.hex_5a.hex_c6.Def_Submission_Weighted_GlobalParameters
import Theorems.hex_25.hex_3b.Thm_ThreeSum_Parameters_log_two_pos

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalParameters
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : 0<Real.log 2 := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold Real.log; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
