-- Prove2me | solution 1 for GlobalTheory.T.scalar_section_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T14:51:57.100938+00:00
-- url     : https://prove2.me/submissions/e5bda57b-3908-464c-8a55-5edf8284673e

import Mathlib
import Definitions.hex_63.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarSectionExists
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_bf.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarSectionExistsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_65.hex_2f.Thm_GlobalTheory_CompanionTheory_ScalWall_tScal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ResidueKilled.Tr
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : TScal := by
  first | exact @GlobalTheory.CompanionTheory.ScalWall.tScal | exact GlobalTheory.CompanionTheory.ScalWall.tScal | (intros; apply GlobalTheory.CompanionTheory.ScalWall.tScal <;> assumption)
end _root_.GlobalTheory.T
