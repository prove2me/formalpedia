-- Prove2me | solution 1 for PositivityTheory.RgEis.Sp.siegelEisensteinContinuation_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:06.978645+00:00
-- url     : https://prove2.me/submissions/4367b2be-6ff5-4290-ada9-20d4f45804c1

import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_6c.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionExistsStatement
import Definitions.hex_bd.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartSectionExistsStatement
import Definitions.hex_bf.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarSectionExistsStatement
import Definitions.hex_f5.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DivisibilityStatementStatement
import Definitions.hex_bd.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_PositiveSumGrowth_AbsAPos
import Definitions.hex_7b.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_SiegelEisensteinContinuationOf
import Theorems.hex_07.hex_68.Thm_GlobalTheory_T_chart_section_exists
import Theorems.hex_98.hex_48.Thm_GlobalTheory_T_divisibility_statement
import Theorems.hex_50.hex_d7.Thm_GlobalTheory_T_scalar_section_exists
import Theorems.hex_49.hex_7e.Thm_GlobalTheory_T_standard_section_exists
import Theorems.hex_ae.hex_26.Thm_ResidueKilled_Tr_tTop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgEis PositivityTheory.RgEis.Sp
open ResidueKilled.Tr
namespace PositivityTheory.RgEis.Sp
theorem _root_.solution (hD : Dict) (hI : DictInf) (hL : SecLaw) (hW : WallLaw) (hG : CMGood)
    (hT : GrpTop) (hB : BdetLaw) (hE : ExtLaw) (hP : ParLaw) (hS : SgAll) : GlobalTheory.Published.SiegelEisensteinContinuation :=
  ResidueKilled.Tr.tTop hG hT hB hE hP hS (GlobalTheory.T.chart_section_exists hD hI GlobalTheory.T.standard_section_exists) (GlobalTheory.T.scalar_section_exists hL hW) GlobalTheory.T.divisibility_statement
end PositivityTheory.RgEis.Sp
