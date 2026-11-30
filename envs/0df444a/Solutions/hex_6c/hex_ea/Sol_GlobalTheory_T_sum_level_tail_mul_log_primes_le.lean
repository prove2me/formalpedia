-- Prove2me | solution 1 for GlobalTheory.T.sum_level_tail_mul_log_primes_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:31:46.716767+00:00
-- url     : https://prove2.me/submissions/ceb0d86d-eace-4b21-aeb2-ab61dd1ab5f6

import Mathlib
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumLevelTailMulLogPrimesLe
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_2a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumLevelTailMulLogPrimesLeStatement
import Theorems.hex_1c.hex_9c.Thm_GlobalTheory_FlowProgramme_main
import Theorems.hex_fe.hex_bf.Thm_GlobalTheory_LevelsOrbits_main
import Theorems.hex_8e.hex_90.Thm_GlobalTheory_TailPrimeSum_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Formalism.UnitaryBoundIntegral.ThBounds ∧ ∀ (k : ℕ) (Q : Finset ℕ), 1 ≤ k → (∀ p ∈ Q, p.Prime) → ∑ p ∈ Q, thl k p * Real.log p ≤ 20 / k := by
  first | exact @GlobalTheory.TailPrimeSum.main | exact GlobalTheory.TailPrimeSum.main | (intros; apply GlobalTheory.TailPrimeSum.main <;> assumption)
end _root_.GlobalTheory.T
