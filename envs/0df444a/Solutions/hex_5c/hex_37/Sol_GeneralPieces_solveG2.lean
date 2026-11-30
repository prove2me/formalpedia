-- Prove2me | solution 1 for GeneralPieces.solveG2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:49:51.30466+00:00
-- url     : https://prove2.me/submissions/f17ba90a-f091-4523-a143-bb20716e1d38

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_66.hex_a0.Def_GeneralPieces_Tied_Defs
import Definitions.hex_a2.hex_d0.Def_GeneralPieces_Rec_Seq
import Definitions.hex_f8.hex_32.Def_GeneralPieces_Rec_Chain
import Definitions.hex_e2.hex_0b.Def_GeneralPieces_Rec_Descend
import Definitions.hex_a6.hex_61.Def_GeneralPieces_Rec_Level
import Definitions.hex_cf.hex_e2.Def_ClauseBound_Gen_Pick
import Definitions.hex_ac.hex_2d.Def_ClauseBound_Gen_Seq
import Definitions.hex_9e.hex_39.Def_ClauseBound_Alg_Need
import Definitions.hex_b4.hex_44.Def_ClauseBound_Alg_Enum
import Definitions.hex_91.hex_61.Def_ClauseBound_Alg_Grid
import Definitions.hex_bb.hex_df.Def_ClauseBound_Alg_CertEnum
import Definitions.hex_1d.hex_27.Def_ClauseBound_Alg_CertGridG
import Definitions.hex_6c.hex_c5.Def_ClauseBound_Alg_CertLevel
import Definitions.hex_46.hex_c9.Def_PaddedDescent_Col_CertG
import Definitions.hex_b9.hex_ca.Def_GeneralPieces_Rec_PartB
import Theorems.hex_c3.hex_0f.Thm_ClauseBound_Alg_Enum_stEnum
import Theorems.hex_ef.hex_1b.Thm_ClauseBound_Alg_Grid_stGrid
import Theorems.hex_e2.hex_fa.Thm_GeneralPieces_Descend_stSolveG2
import Theorems.hex_92.hex_9b.Thm_GeneralPieces_Level_stExpandG2


set_option autoImplicit false
section
section
open GeneralPieces
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Gen Levels.Gen
namespace GeneralPieces
theorem _root_.solution (P : PiecesF) : StSolveG2 P := Descend.stSolveG2 P (Level.stExpandG2 P (Grid.stGrid P) Enum.stEnum)
end GeneralPieces
