-- Prove2me | solution 3 for BKAR.Forest.ActiveExtension.singletonGrowth_eq_consGrowth_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:17.838487+00:00
-- url     : https://prove2.me/submissions/9317fafb-f36b-4f7a-b74a-d6d0c8b8a121

import Definitions.hex_fb.hex_c6.Def_BKAR_OrderedTerminal
import Definitions.hex_72.hex_4d.Def_BKAR_OrderedRecursion
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveExtension
variable {F G : Forest V} {e : Edge V} {order : List (Edge V)}
theorem solution (h : ActiveExtension F e) :
    h.singletonGrowth = h.consGrowth (OrderedGrowth.nil h.forest) := by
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
  | (try unfold h.singletonGrowth; try unfold h.consGrowth; try unfold OrderedGrowth.nil; first | rfl | simp_all | ring | omega | grind | aesop)
