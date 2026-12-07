-- Prove2me | solution 1 for GlobalTheory.T.uniformizer_existence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:24:28.931153+00:00
-- url     : https://prove2.me/submissions/3ec53bff-9e51-481b-b087-62432fcab16c

import Mathlib
import Definitions.hex_db.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerExistence
import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Definitions.hex_cd.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerExistenceStatement
import Theorems.hex_c6.hex_57.Thm_GlobalTheory_CompanionTheory_LocalUnif_unifEx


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
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.UnifEx := by
  first | exact @GlobalTheory.CompanionTheory.LocalUnif.unifEx | exact GlobalTheory.CompanionTheory.LocalUnif.unifEx | (intros; apply GlobalTheory.CompanionTheory.LocalUnif.unifEx <;> assumption)
end _root_.GlobalTheory.T
