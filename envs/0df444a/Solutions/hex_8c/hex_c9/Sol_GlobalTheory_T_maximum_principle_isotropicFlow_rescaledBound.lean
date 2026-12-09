-- Prove2me | solution 1 for GlobalTheory.T.maximum_principle_isotropicFlow_rescaledBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:42:42.12582+00:00
-- url     : https://prove2.me/submissions/aa94df6e-1069-40b9-8924-73a30f8accb7

import Mathlib
import Definitions.hex_de.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MaximumPrincipleIsotropicFlowRescaledBound
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_ea.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MaximumPrincipleIsotropicFlowRescaledBoundStatement
import Theorems.hex_23.hex_2d.Thm_GlobalTheory_CuspStep_stepBound
import Theorems.hex_00.hex_00.Thm_GlobalTheory_PushInv_spread


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ) (w : ℝ), X.IsSec la P → FreqNonneg X la P → (∀ τ, X.spread la τ / 2 ≤ w) → StepBound X w (X.pnorm la P) := by
  first | exact @GlobalTheory.CuspStep.stepBound | exact GlobalTheory.CuspStep.stepBound | (intros; apply GlobalTheory.CuspStep.stepBound <;> assumption)
end _root_.GlobalTheory.T
