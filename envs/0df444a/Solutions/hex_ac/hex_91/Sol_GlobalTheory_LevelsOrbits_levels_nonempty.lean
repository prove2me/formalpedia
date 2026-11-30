-- Prove2me | solution 1 for GlobalTheory.LevelsOrbits.levels_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:35:08.421836+00:00
-- url     : https://prove2.me/submissions/2f2273d7-efaf-4542-8029-2c22cb4e5881

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CyclicSolvable
import Definitions.hex_ae.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSums

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.L2.DIV Formalism.BasicNotions Formalism.UnitaryBoundIntegral
open GlobalTheory GlobalTheory.LevelsOrbits
namespace GlobalTheory.LevelsOrbits
theorem _root_.solution (k l : ℕ) (hl : 2 ≤ l) :
    {i : ℕ | Odd i ∧ 3 ≤ i ∧ (k : ℝ) ^ ((3 : ℝ) / 2) < (l : ℝ) ^ i}.Nonempty := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((k : ℝ) ^ ((3 : ℝ) / 2)) (show (1 : ℝ) < l by linarith)
  refine ⟨2 * n + 3, ⟨n + 1, by ring⟩, by omega, hn.trans_le ?_⟩
  exact pow_le_pow_right₀ (by linarith) (by omega)
end GlobalTheory.LevelsOrbits
