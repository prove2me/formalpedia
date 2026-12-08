-- Prove2me | solution 3 for O3.stage9Theta_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:51.4888+00:00
-- url     : https://prove2.me/submissions/7af3535d-52d1-441a-9ae5-15c2e8e04c51

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
open O3
theorem solution (n : ℕ) :
    stage9Theta n 0 = ogmgThetaZero n := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold stage9Theta; try unfold ogmgThetaZero; first | rfl | simp_all | ring | omega | grind | aesop)
