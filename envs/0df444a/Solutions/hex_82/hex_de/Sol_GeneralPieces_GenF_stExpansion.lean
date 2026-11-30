-- Prove2me | solution 1 for GeneralPieces.GenF.stExpansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:43:49.616716+00:00
-- url     : https://prove2.me/submissions/f9f1cfcb-0052-4adc-bc03-629e6bc1d5c7

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_5f.hex_31.Def_GeneralPieces_GenF_Commute
import Definitions.hex_ec.hex_dc.Def_GeneralPieces_GenF_Normal
import Definitions.hex_fe.hex_95.Def_GeneralPieces_GenF_YMain
import Definitions.hex_a3.hex_aa.Def_GeneralPieces_GenF_Assemble
import Definitions.hex_86.hex_22.Def_GeneralPieces_Series_LemmaQ
import Definitions.hex_4e.hex_a0.Def_GeneralPieces_GenF_Main
import Theorems.hex_40.hex_41.Thm_GeneralPieces_GenF_stN1
import Theorems.hex_8d.hex_8f.Thm_GeneralPieces_GenF_stN2
import Theorems.hex_a8.hex_61.Thm_GeneralPieces_GenF_stN3
import Theorems.hex_70.hex_c9.Thm_GeneralPieces_GenF_stNeq
import Theorems.hex_fb.hex_68.Thm_GeneralPieces_GenF_stTwoOrders
import Theorems.hex_af.hex_37.Thm_GeneralPieces_GenF_stY
import Theorems.hex_4a.hex_8d.Thm_GeneralPieces_stExpansion_of


set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
namespace GeneralPieces.GenF
theorem _root_.solution : GeneralPieces.Series.StExpansion := GeneralPieces.stExpansion_of stTwoOrders (stN1 stNeq) stN2 (stN3 stNeq) stY
end GeneralPieces.GenF
