-- Prove2me | solution 3 for Formalism.L2.DIV.FunSharpTop.reExp_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:52:34.748616+00:00
-- url     : https://prove2.me/submissions/b7fba413-b1bf-4843-add3-9b17f0e53f3c

import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_ce.hex_23.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_SharpFunctions_MidExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.FunSharpTop
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk
theorem solution {eps : ℝ} (Fm : FamP eps) (f : List ℝ → ℝ) (CH : ℝ) :
    reExp f (Fm.cOut ++ Fm.cMid CH) = Fm.cOut ++ Fm.cMid (f Fm.cOut) := by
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
  | (try unfold reExp; try unfold Fm.cOut; try unfold Fm.cMid; first | rfl | ring | abel | norm_num | simp_all | grind)
