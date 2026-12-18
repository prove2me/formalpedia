-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Fin.siegelWeilStd_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T21:55:59.628275+00:00
-- url     : https://prove2.me/submissions/2c1d3304-43cf-41ef-a494-33f354f4ca4a

import Definitions.hex_80.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilStandard_SiegelWeilStdOf
import Definitions.hex_6c.hex_38.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_GoodSigPq
import Definitions.hex_1c.hex_f6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_PolyKFinOf
import Definitions.hex_70.hex_dc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_GIdilFull
import Definitions.hex_a2.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DarbouxCharts_BorelTup
import Definitions.hex_2e.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolLeadB
import Definitions.hex_0e.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilStandard_SiegelWeilStdMid
import Theorems.hex_65.hex_8e.Thm_PositivityTheory_SiegelWeilFormula_Fin_locInst_of
import Theorems.hex_cd.hex_53.Thm_PI_EagonNorthcottZ_KK
import Theorems.hex_4e.hex_bd.Thm_PositivityTheory_Rg_Sw_HSt_holLeadB
import Theorems.hex_e8.hex_19.Thm_PositivityTheory_SiegelWeilFormula_Atop_siegelWeilStd_of
import Theorems.hex_cc.hex_a7.Thm_PositivityTheory_SiegelWeilFormula_Fin_siegelWeilStd_of
import Theorems.hex_3b.hex_07.Thm_PositivityTheory_SiegelWeilFormula_Fin_tAll_of
import Theorems.hex_90.hex_0c.Thm_PositivityTheory_SiegelWeilFormula_KAway_awayAct_of_tAll
import Theorems.hex_8e.hex_fd.Thm_PositivityTheory_SiegelWeilFormula_KFock_fockMem
import Theorems.hex_b0.hex_33.Thm_PositivityTheory_SiegelWeilFormula_KK_polyKFin_of
import Theorems.hex_21.hex_e1.Thm_PositivityTheory_SiegelWeilFormula_KLI_locInst_of
import Theorems.hex_9e.hex_7f.Thm_PositivityTheory_SiegelWeilFormula_Kdil_gIdil_full
import Theorems.hex_69.hex_d5.Thm_PositivityTheory_SiegelWeilFormula_kfour_auxEx
import Theorems.hex_71.hex_34.Thm_PositivityTheory_SiegelWeilFormula_locOpEx_of_tAll


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Fin
namespace PositivityTheory.SiegelWeilFormula.Fin
theorem _root_.solution (hW : TWeyl) (hKP : KFinPoly) (hLD : LDEx) (hCT : CTSplit) : SiegelWeilStd :=
  have hT := tAll_of hW
  siegelWeilStd_of hT (locInst_of hT)
    (Kdil.gIdil_full hT kfour.auxEx (locOpEx_of_tAll hT) (KAway.awayAct_of_tAll hT) (locInst_of hT)) hKP
    (KK.polyKFin_of hT KFock.fockMem) hLD hCT HSt.holLeadB
end PositivityTheory.SiegelWeilFormula.Fin
