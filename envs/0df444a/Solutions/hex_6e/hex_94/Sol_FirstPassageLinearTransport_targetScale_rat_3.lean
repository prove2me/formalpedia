-- Prove2me | solution 3 for FirstPassageLinearTransport.targetScale_rat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:45:55.155715+00:00
-- url     : https://prove2.me/submissions/df9e536d-e695-4a67-a3d6-8914984f8daa

import Definitions.hex_d9.hex_42.Def_FirstPassageLinearTransport_FirstBadEnvelope
import Definitions.hex_37.hex_d3.Def_FirstPassageLinearTransport_Pullback
import Definitions.hex_81.hex_72.Def_FirstPassageLinearTransport_RecertificationStep
set_option autoImplicit true
open FirstPassageLinearTransport
noncomputable section
theorem solution (r : ℚ) (m : ℕ) :
    targetScale (r : ℝ) m = 2 ^ rationalTargetRank r m := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold rationalTargetRank; first | rfl | omega | ring | norm_num | simp_all | grind)
