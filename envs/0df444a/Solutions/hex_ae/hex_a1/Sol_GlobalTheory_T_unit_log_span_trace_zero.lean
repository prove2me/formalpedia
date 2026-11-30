-- Prove2me | solution 1 for GlobalTheory.T.unit_log_span_trace_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:50:21.986196+00:00
-- url     : https://prove2.me/submissions/5b009671-8d6b-45d5-9411-4ba39103a156

import Mathlib
import Definitions.hex_bc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogSpanTraceZero
import Mathlib
import Definitions.hex_bf.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogSpanTraceZeroStatement
import Theorems.hex_08.hex_ac.Thm_GlobalTheory_conjInvariant_sum_zero_eq_sum_log_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (c : (F →+* ℂ) → ℝ), (∀ σ, c ((starRingEnd ℂ).comp σ) = c σ) → ∑ σ, c σ = 0 → ∃ (m : ℕ) (u : Fin m → (𝓞 F)ˣ) (r : Fin m → ℝ), ∀ σ, c σ = ∑ j, r j * Real.log (‖σ ((u j : 𝓞 F) : F)‖ ^ 2) := by
  first | exact @GlobalTheory.conjInvariant_sum_zero_eq_sum_log_units | exact GlobalTheory.conjInvariant_sum_zero_eq_sum_log_units | (intros; apply GlobalTheory.conjInvariant_sum_zero_eq_sum_log_units <;> assumption)
end _root_.GlobalTheory.T
