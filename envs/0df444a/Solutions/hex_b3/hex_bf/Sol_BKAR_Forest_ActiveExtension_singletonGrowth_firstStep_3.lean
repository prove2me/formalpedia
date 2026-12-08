-- Prove2me | solution 3 for BKAR.Forest.ActiveExtension.singletonGrowth_firstStep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:47:43.283409+00:00
-- url     : https://prove2.me/submissions/22441218-a2e6-4548-a51e-8a06182b6363

import Definitions.hex_ea.hex_dd.Def_BKAR_OrderedBranch
import Definitions.hex_fb.hex_c6.Def_BKAR_OrderedTerminal
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveExtension
variable {F : Forest V} {e : Edge V}
theorem solution (h : ActiveExtension F e) :
    h.singletonGrowth.firstStep = h.extension := by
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
  | (try unfold h.singletonGrowth.firstStep; try unfold h.extension; first | rfl | ring | abel | norm_num | simp_all | grind)
