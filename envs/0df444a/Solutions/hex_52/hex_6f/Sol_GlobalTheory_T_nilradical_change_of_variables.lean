-- Prove2me | solution 1 for GlobalTheory.T.nilradical_change_of_variables
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:38:11.00713+00:00
-- url     : https://prove2.me/submissions/a64b3b7f-1ffa-4619-b307-ff819ed36275

import Mathlib
import Definitions.hex_65.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalChangeOfVariables
import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_43.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalChangeOfVariablesStatement
import Theorems.hex_f4.hex_4d.Thm_GlobalTheory_CompanionTheory_LocVan_nilChange_of_flag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.LocVan.NilChange := by
  first | exact @GlobalTheory.CompanionTheory.LocVan.nilChange_of_flag | exact GlobalTheory.CompanionTheory.LocVan.nilChange_of_flag | (intros; apply GlobalTheory.CompanionTheory.LocVan.nilChange_of_flag <;> assumption)
end _root_.GlobalTheory.T
