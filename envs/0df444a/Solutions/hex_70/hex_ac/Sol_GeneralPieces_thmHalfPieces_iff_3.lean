-- Prove2me | solution 3 for GeneralPieces.thmHalfPieces_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:06:08.893078+00:00
-- url     : https://prove2.me/submissions/43f9f4da-20ec-4b30-a878-309853f4f770

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_42.hex_f2.Def_GeneralPieces_Tied_BoundDefs
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_72.hex_63.Def_GeneralPieces_Num_Asymptotic
import Definitions.hex_d9.hex_6d.Def_GeneralPieces_Half_Main
import Definitions.hex_27.hex_7f.Def_GeneralPieces_Tied_Bound
set_option autoImplicit false
section
section
open GeneralPieces
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Inst.Rec ClauseBound.Inst.Half GeneralPieces.Half
theorem solution : AppRunningTime.ThmHalfPieces ↔ ∃ c P A val, Tied.IsPiecesB c P A val := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold AppRunningTime.ThmHalfPieces; try unfold val; try unfold Tied.IsPiecesB; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
