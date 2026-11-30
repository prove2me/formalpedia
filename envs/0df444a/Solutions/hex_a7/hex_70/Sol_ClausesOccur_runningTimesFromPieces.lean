-- Prove2me | solution 1 for ClausesOccur.runningTimesFromPieces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:59:53.324239+00:00
-- url     : https://prove2.me/submissions/8ab4988b-6520-43ab-9cd4-60ad6f11771d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_86.hex_fe.Def_OccurM_TiedDefs
import Definitions.hex_8f.hex_5d.Def_OccurM_Arith
import Definitions.hex_b1.hex_07.Def_OccurM_Top
import Definitions.hex_d0.hex_68.Def_GeneralPieces_Main
import Definitions.hex_27.hex_7f.Def_GeneralPieces_Tied_Bound
import Definitions.hex_fc.hex_1b.Def_GeneralPieces_Num_PartD
import Definitions.hex_72.hex_63.Def_GeneralPieces_Num_Asymptotic
import Definitions.hex_a6.hex_58.Def_OccurM_Main
import Theorems.hex_cf.hex_88.Thm_ClausesOccur_countsFromPieces
import Theorems.hex_c1.hex_62.Thm_AppRunningTime_thmRunningTime
import Theorems.hex_4c.hex_07.Thm_ClauseBound_Inst_Half_CertSmall_d
import Theorems.hex_d6.hex_27.Thm_GeneralPieces_thmRunningTime


set_option autoImplicit false
section
section
open ClausesOccur
open Turing MainTheoremForms
namespace ClausesOccur
theorem _root_.solution : RunningTimesFromPieces :=
  ⟨AppRunningTime.thmRunningTime.a, AppRunningTime.thmRunningTime.b, countsFromPieces, AppRunningTime.thmRunningTime.c_n, AppRunningTime.thmRunningTime.d⟩
end ClausesOccur
