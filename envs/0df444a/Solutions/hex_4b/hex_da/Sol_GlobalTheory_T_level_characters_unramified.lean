-- Prove2me | solution 1 for GlobalTheory.T.level_characters_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T23:43:46.39216+00:00
-- url     : https://prove2.me/submissions/0f54b1e0-9885-47c3-ab8d-6b578230d6ce

import Mathlib
import Definitions.hex_0b.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelCharactersUnramified
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_93.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelCharactersUnramifiedStatement
import Theorems.hex_2c.hex_97.Thm_GlobalTheory_CompanionTheory_GunrLevChars_levChars


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.LevChars := by
  first | exact @GlobalTheory.CompanionTheory.GunrLevChars.levChars | exact GlobalTheory.CompanionTheory.GunrLevChars.levChars | (intros; apply GlobalTheory.CompanionTheory.GunrLevChars.levChars <;> assumption)
end _root_.GlobalTheory.T
