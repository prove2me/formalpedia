-- Prove2me | solution 1 for GlobalTheory.T.multiplicity_power_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:21:14.066599+00:00
-- url     : https://prove2.me/submissions/45dae91e-07cf-4293-adb5-d4916601d0b7

import Mathlib
import Definitions.hex_ad.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityPowerFormula
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_32.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityPowerFormulaStatement
import Theorems.hex_11.hex_ae.Thm_GlobalTheory_CompanionTheory_GunrNu_nuPow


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
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.NuPow := by
  first | exact @GlobalTheory.CompanionTheory.GunrNu.nuPow | exact GlobalTheory.CompanionTheory.GunrNu.nuPow | (intros; apply GlobalTheory.CompanionTheory.GunrNu.nuPow <;> assumption)
end _root_.GlobalTheory.T
