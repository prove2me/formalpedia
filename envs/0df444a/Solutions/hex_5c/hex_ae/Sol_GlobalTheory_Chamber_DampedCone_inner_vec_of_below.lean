-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.inner_vec_of_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:08:12.417164+00:00
-- url     : https://prove2.me/submissions/56e2e702-eb01-48ca-9ef7-4dba9ce4fae1

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution {a b : SV k} (h : Below a b) :
    ⟪vec a, vec b⟫_ℝ = ⟪vec a, vec a⟫_ℝ ∧ ⟪vec a, vec a⟫_ℝ ≤ ⟪vec b, vec b⟫_ℝ := by
  simp only [vec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine ⟨sum_congr rfl fun i _ => ?_, sum_le_sum fun i _ => ?_⟩ <;> by_cases hi : a i = 0
  · simp [hi]
  · rw [h i hi]
  · simpa [hi] using mul_self_nonneg (b i : ℝ)
  · rw [h i hi]
end GlobalTheory.Chamber.DampedCone
