-- Prove2me | solution 1 for FixedWidth.runningTimesFromPieces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:52:33.874128+00:00
-- url     : https://prove2.me/submissions/4ade9345-f3c7-44e3-8020-c9b3dd1e30b4

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_82.hex_1a.Def_FixedWidthSteps_Numbers
import Definitions.hex_bb.hex_80.Def_FixedWidthSteps_Small
import Definitions.hex_5e.hex_27.Def_FixedWidthSteps_Hypothesis
import Definitions.hex_b0.hex_68.Def_FixedWidthSteps_Choice
import Definitions.hex_7f.hex_30.Def_FixedWidthSteps_Sentence
import Definitions.hex_9f.hex_5c.Def_PairsToBound_Pairs
import Definitions.hex_8a.hex_06.Def_PairsToBound_Width
import Definitions.hex_e3.hex_16.Def_PairsToBound_FrontEnd
import Definitions.hex_40.hex_b4.Def_PairsToBound_Exhaust
import Definitions.hex_38.hex_51.Def_TwoMachines_Main
import Definitions.hex_fb.hex_9e.Def_RecursionToBound_Main
import Definitions.hex_a6.hex_58.Def_OccurM_Main
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_3f.hex_64.Def_FixedWidthSteps_Main
import Theorems.hex_16.hex_bd.Thm_FixedWidth_countsFromPieces
import Theorems.hex_4c.hex_07.Thm_ClauseBound_Inst_Half_CertSmall_d
import Theorems.hex_cf.hex_88.Thm_ClausesOccur_countsFromPieces
import Theorems.hex_3f.hex_2c.Thm_FixedWidth_provisoHolds
import Theorems.hex_7d.hex_0b.Thm_GeneralPieces_PartA_thmRunningTime_a
import Theorems.hex_0f.hex_28.Thm_GeneralPieces_PartD_thmRunningTime_d
import Theorems.hex_0e.hex_1b.Thm_GeneralPieces_thmRunningTime_a
import Theorems.hex_d9.hex_55.Thm_GeneralPieces_thmRunningTime_b
import Theorems.hex_cb.hex_20.Thm_GeneralPieces_thmRunningTime_d


set_option autoImplicit false
section
section
open FixedWidth
open FixedWidthSteps
namespace FixedWidth
theorem _root_.solution : RunningTimesFromPieces :=
  { a := GeneralPieces.thmRunningTime_a
    b := GeneralPieces.thmRunningTime_b
    c_m := ClausesOccur.countsFromPieces
    c_n := countsFromPieces
    c_proviso := provisoHolds
    d := GeneralPieces.thmRunningTime_d }
end FixedWidth
