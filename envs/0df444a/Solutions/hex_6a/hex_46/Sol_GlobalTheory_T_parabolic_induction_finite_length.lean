-- Prove2me | solution 1 for GlobalTheory.T.parabolic_induction_finite_length
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:36:41.885951+00:00
-- url     : https://prove2.me/submissions/bff1525f-42e7-4d9a-afb9-df9c36cbe987

import Mathlib
import Theorems.hex_83.hex_3d.Thm_GlobalTheory_CompanionTheory_BZInd_inductionFiniteLength
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_db.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLengthStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.SmGL.InductionFiniteLength k := by
  exact GlobalTheory.CompanionTheory.BZInd.inductionFiniteLength
