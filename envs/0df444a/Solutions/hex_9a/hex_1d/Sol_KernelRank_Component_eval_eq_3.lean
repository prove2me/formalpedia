-- Prove2me | solution 3 for KernelRank.Component.eval_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:34:20.431913+00:00
-- url     : https://prove2.me/submissions/57b553ba-b15e-4674-ab3c-6585770b190d

import Definitions.hex_7a.hex_b7.Def_KernelRankLean_RealExpPoly
import Definitions.hex_db.hex_b8.Def_KernelRankLean_Defs
import Definitions.hex_82.hex_84.Def_KernelRankLean_Representation
set_option autoImplicit true
open Complex Polynomial
open KernelRank
theorem solution (c : Component) (s : ℝ) : c.eval s = (expPoly c.poly c.rate s).re := by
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
  | (try unfold c.eval; try unfold expPoly; try unfold c.poly; first | rfl | ring | abel | norm_num | simp_all | grind)
