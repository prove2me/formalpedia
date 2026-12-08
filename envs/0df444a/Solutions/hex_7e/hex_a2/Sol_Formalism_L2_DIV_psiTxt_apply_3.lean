-- Prove2me | solution 3 for Formalism.L2.DIV.psiTxt_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:25.511362+00:00
-- url     : https://prove2.me/submissions/0f38bf4e-8382-46b6-9e04-0da6f9998e5c

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
variable (D : Formalism.BasicNotions.D7)
theorem solution {PP : Pl D.host.E} {n : ℕ} [NeZero n] (res : kP PP ≃+* ZMod n) (c : kP PP) :
    psiTxt D res c = ZMod.stdAddChar (res (xiBar D PP * c)) := by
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
  | (try unfold psiTxt; try unfold res; try unfold ZMod.stdAddChar; first | rfl | simp_all | ring | omega | grind | aesop)
