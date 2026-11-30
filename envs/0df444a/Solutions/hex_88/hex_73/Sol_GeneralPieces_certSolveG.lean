-- Prove2me | solution 1 for GeneralPieces.certSolveG
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:27:43.120603+00:00
-- url     : https://prove2.me/submissions/3f247d72-91b9-436b-8d5a-8acdc618a973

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
import Theorems.hex_2b.hex_f9.Thm_ClauseBound_Alg_CertEnum_stCertBruteK
import Theorems.hex_f3.hex_52.Thm_ClauseBound_Alg_CertEnum_stCertEnum
import Theorems.hex_ba.hex_fa.Thm_ClauseBound_Alg_CertGridG_stCertGrid
import Theorems.hex_13.hex_0f.Thm_ClauseBound_Alg_CertGridG_stCertLam
import Theorems.hex_62.hex_41.Thm_ClauseBound_Alg_CertLevel_stCertExpandG
import Theorems.hex_14.hex_6a.Thm_ClauseBound_Alg_CertLevel_stCertSolveG
import Theorems.hex_3d.hex_28.Thm_PaddedDescent_F_certRebalG


set_option autoImplicit false
section
section
open GeneralPieces
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Gen Levels.Gen
namespace GeneralPieces
theorem _root_.solution (P : PiecesF) : StCertSolveG P :=
  CertLevel.stCertSolveG P (CertGridG.stCertLam P)
    (CertLevel.stCertExpandG P (CertGridG.stCertGrid P) (CertGridG.stCertLam P) CertEnum.stCertEnum PaddedDescent.F.certRebalG) CertEnum.stCertBruteK
end GeneralPieces
