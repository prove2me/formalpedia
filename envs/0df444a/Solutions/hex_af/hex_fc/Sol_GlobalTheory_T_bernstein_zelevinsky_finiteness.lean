-- Prove2me | solution 1 for GlobalTheory.T.bernstein_zelevinsky_finiteness
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:12:57.033811+00:00
-- url     : https://prove2.me/submissions/4e33fa20-7711-47d7-a18e-ffb7373eab10

import Mathlib
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_5f.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFinitenessStatement
import Theorems.hex_d7.hex_b4.Thm_GlobalTheory_CompanionTheory_Published_bernsteinZelevinskyFiniteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.Published.BernsteinZelevinskyFiniteness := by
  first | exact @GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness | exact GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness | (intros; apply GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness <;> assumption)
