-- Prove2me | solution 1 for GlobalTheory.LevelsOrbits.levelBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:06:30.277095+00:00
-- url     : https://prove2.me/submissions/bdd0760f-e5f8-4d7d-8e25-20b3aaebccc0

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CyclicSolvable
import Definitions.hex_ae.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSums
import Theorems.hex_37.hex_9f.Thm_GlobalTheory_LevelsOrbits_thlEq
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
theorem _root_.solution : LevelBound := by
  intro k l hk hl
  have hl' : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 ≤ Real.log k := Real.log_nonneg hk'
  obtain ⟨⟨r, hr⟩, h3, -, -⟩ := thlEq k l hk (by omega)
  by_cases h : i0 k l = 3
  · rw [h]; push_cast; linarith
  · obtain ⟨j, hj⟩ : ∃ j, i0 k l = j + 2 := ⟨i0 k l - 2, by omega⟩
    have hn : j ∉ {i : ℕ | Odd i ∧ 3 ≤ i ∧ (k : ℝ) ^ ((3 : ℝ) / 2) < (l : ℝ) ^ i} :=
      Nat.notMem_of_lt_sInf (show j < i0 k l by omega)
    have hle : (l : ℝ) ^ j ≤ (k : ℝ) ^ ((3 : ℝ) / 2) := by
      by_contra hc
      exact hn ⟨⟨r - 1, by omega⟩, by omega, not_le.1 hc⟩
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_pow, Real.log_rpow (by linarith)] at h1
    have h2 : 1 ≤ Real.log l := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    have h4 : (j : ℝ) ≤ j * Real.log l := le_mul_of_one_le_right (by positivity) h2
    rw [hj]; push_cast; linarith
end GlobalTheory.LevelsOrbits
