-- Prove2me | solution 1 for GlobalTheory.T.class_level_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:40:15.656549+00:00
-- url     : https://prove2.me/submissions/8220fc06-7152-41cb-abdf-586410fde328

import Mathlib
import Definitions.hex_2c.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClassLevelFormula
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_40.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClassLevelFormulaStatement
import Theorems.hex_f8.hex_31.Thm_GlobalTheory_CompanionTheory_GunrClassLev_classLev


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
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.ClassLev := by
  first | exact @GlobalTheory.CompanionTheory.GunrClassLev.classLev | exact GlobalTheory.CompanionTheory.GunrClassLev.classLev | (intros; apply GlobalTheory.CompanionTheory.GunrClassLev.classLev <;> assumption)
end _root_.GlobalTheory.T
