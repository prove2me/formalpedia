-- Prove2me | solution 2 for Q783.fk_ra_q809l
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:54.854151+00:00
-- url     : https://prove2.me/submissions/a70d428e-991e-4ab1-89fd-3d12a006c659

import Mathlib
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
open Q783
open Arm64 ChachaPolyCt Q772
variable {k : State → State} {s₀ S T : Bool → State} {Q : (Bool → State) → Prop}
theorem solution (S : Bool → State) (tpc : BitVec 64) (b : Bool) : (fk S tpc b).regs.read 30 = tpc := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold tpc; try unfold regs.read; first | rfl | ring | abel | norm_num | simp_all | grind)
