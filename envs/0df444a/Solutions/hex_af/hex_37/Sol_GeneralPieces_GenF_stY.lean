-- Prove2me | solution 1 for GeneralPieces.GenF.stY
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:41:21.046461+00:00
-- url     : https://prove2.me/submissions/104dad42-e517-42e6-b84d-e131cbb76e7f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6d.hex_11.Def_GeneralPieces_GenF_Y
import Definitions.hex_f9.hex_8f.Def_Eth_16a5ce4_GeneralPieces_GenF_Y2_Definitions
import Definitions.hex_db.hex_b3.Def_GeneralPieces_GenF_YY
import Definitions.hex_fe.hex_95.Def_GeneralPieces_GenF_YMain
import Theorems.hex_15.hex_ae.Thm_GeneralPieces_GenF_stY1
import Theorems.hex_35.hex_6d.Thm_P2M_GeneralPieces_GenF_stY1__c53da1e828a5
import Theorems.hex_a6.hex_f0.Thm_GeneralPieces_GenF_stOp0
import Theorems.hex_59.hex_df.Thm_GeneralPieces_GenF_stY2
import Theorems.hex_c1.hex_b3.Thm_GeneralPieces_GenF_stXo
import Theorems.hex_54.hex_d2.Thm_GeneralPieces_GenF_Y2
import Theorems.hex_39.hex_a3.Thm_GeneralPieces_GenF_stY_of


set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
namespace GeneralPieces.GenF
theorem _root_.solution : StY := stY_of stY1 stY1' stOp0 stY2 stXo
end GeneralPieces.GenF
