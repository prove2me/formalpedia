-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.mem_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:06:10.992427+00:00
-- url     : https://prove2.me/submissions/040b40d6-7e06-4ab6-b5f5-8fbb8fd0cb47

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
theorem _root_.solution {P : Finset (SV k)} {x : A0 k} (h : ∀ q ∈ P, ⟪x, vec q⟫_ℝ = 0) : x ∈ (aP P)ᗮ := by
  refine (Submodule.mem_orthogonal' _ _).2 fun y hy => ?_
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨q, hq, rfl⟩ := hy; exact h q hq
  | zero => simp
  | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
  | smul c y _ hy => rw [real_inner_smul_right, hy, mul_zero]
end GlobalTheory.Chamber.DampedCone
