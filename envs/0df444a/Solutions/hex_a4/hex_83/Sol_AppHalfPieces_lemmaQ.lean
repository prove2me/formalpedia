-- Prove2me | solution 1 for AppHalfPieces.lemmaQ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T06:17:24.005901+00:00
-- url     : https://prove2.me/submissions/b2c28558-30d3-42d6-8986-c0f3c1545d00

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_43.hex_74.Def_AppRunningTimeStatement
import Definitions.hex_ac.hex_90.Def_GeneralPieces_Ring_Basic
import Definitions.hex_1c.hex_e1.Def_ClauseBound_Part_Bounds
import Definitions.hex_ee.hex_0b.Def_GeneralPieces_Ring_OpFacts
import Definitions.hex_19.hex_a4.Def_GeneralPieces_Ring_Op
import Definitions.hex_93.hex_5e.Def_GeneralPieces_Series_Deriv
import Definitions.hex_4e.hex_a0.Def_GeneralPieces_GenF_Main
import Definitions.hex_9c.hex_e7.Def_GeneralPieces_Ring_LemmaQ
import Definitions.hex_86.hex_22.Def_GeneralPieces_Series_LemmaQ
import Definitions.hex_49.hex_52.Def_GeneralPieces_Ring_Bridge
import Definitions.hex_ac.hex_88.Def_GeneralPieces_Ring_Dual
import Definitions.hex_01.hex_2f.Def_GeneralPieces_Ring_Lex
import Definitions.hex_da.hex_3f.Def_GeneralPieces_Ring_Pieces
import Definitions.hex_5c.hex_51.Def_GeneralPieces_Ring_ThmHalfPieces
import Definitions.hex_f1.hex_d3.Def_GeneralPieces_DefGenPieces_ToPure
import Definitions.hex_34.hex_aa.Def_GeneralPieces_DefGenPieces_MayAssume
import Definitions.hex_19.hex_24.Def_GeneralPieces_Group_Lemma
import Definitions.hex_20.hex_e6.Def_GeneralPieces_Group_Calls
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_d9.hex_6d.Def_GeneralPieces_Half_Main
import Definitions.hex_27.hex_7f.Def_GeneralPieces_Tied_Bound
import Definitions.hex_d0.hex_68.Def_GeneralPieces_Main
import Theorems.hex_3d.hex_f1.Thm_AppHalfPieces_opFacts
import Theorems.hex_3d.hex_c0.Thm_AppHalfPieces_o1
import Theorems.hex_20.hex_1a.Thm_AppHalfPieces_stExpansion
import Theorems.hex_82.hex_de.Thm_GeneralPieces_GenF_stExpansion
import Theorems.hex_cf.hex_77.Thm_GeneralPieces_Series_Qk_eq_zero_of
import Theorems.hex_90.hex_da.Thm_GeneralPieces_Series_sum_Qk_of
import Theorems.hex_7e.hex_14.Thm_GeneralPieces_lemmaQ
import Theorems.hex_b6.hex_b7.Thm_GeneralPieces_o1
import Theorems.hex_0a.hex_91.Thm_GeneralPieces_opFacts
import Theorems.hex_2f.hex_43.Thm_GeneralPieces_stBridge
import Theorems.hex_99.hex_33.Thm_P2M_GeneralPieces_Series_Qk_eq_Qk__of_360349fc9d8f


set_option autoImplicit false
section
section
open AppHalfPieces
namespace AppHalfPieces
theorem _root_.solution : LemmaQ :=
  GeneralPieces.lemmaQ GeneralPieces.stBridge opFacts o1
    (fun _ _ hA hb _ s _ _ hπ hσ => GeneralPieces.Series.Qk_eq_Qk'_of stExpansion hA hb s hπ hσ)
    (fun _ _ hA hb _ _ _ _ hπ hσ hs => GeneralPieces.Series.Qk_eq_zero_of stExpansion hA hb hπ hσ hs)
    (fun _ _ hA hb _ _ _ hπ hσ => GeneralPieces.Series.sum_Qk_of stExpansion hA hb hπ hσ)
end AppHalfPieces
