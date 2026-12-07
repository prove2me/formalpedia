-- Prove2me | solution 1 for GlobalTheory.T.existence_test_functions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:28:56.831484+00:00
-- url     : https://prove2.me/submissions/6e580c6c-0392-4e3d-aa21-6caccdc15aa5

import Mathlib
import Definitions.hex_90.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceTestFunctions
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_ee.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceTestFunctionsStatement
import Theorems.hex_41.hex_d9.Thm_GlobalTheory_CompanionTheory_SW_BaseTest_testEx
import Theorems.hex_bd.hex_18.Thm_GlobalTheory_CompanionTheory_SW_MassTest_testEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Base1
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : TestEx := by
  first | exact @GlobalTheory.CompanionTheory.SW.BaseTest.testEx | exact GlobalTheory.CompanionTheory.SW.BaseTest.testEx | (intros; apply GlobalTheory.CompanionTheory.SW.BaseTest.testEx <;> assumption)
end _root_.GlobalTheory.T
