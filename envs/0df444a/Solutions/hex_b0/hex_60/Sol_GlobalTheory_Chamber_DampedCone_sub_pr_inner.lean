-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.sub_pr_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:14:16.9499+00:00
-- url     : https://prove2.me/submissions/e5f90375-1eea-460c-a232-e5b6f5556c5b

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
theorem _root_.solution {P : Finset (SV k)} (x : A0 k) {y : A0 k} (hy : y ∈ aP P) : ⟪x - pr P x, y⟫_ℝ = 0 :=
  Submodule.inner_left_of_mem_orthogonal hy (Submodule.sub_starProjection_mem_orthogonal _)
end GlobalTheory.Chamber.DampedCone
