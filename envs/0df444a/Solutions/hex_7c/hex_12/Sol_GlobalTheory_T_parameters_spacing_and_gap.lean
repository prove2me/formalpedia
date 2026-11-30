-- Prove2me | solution 1 for GlobalTheory.T.parameters_spacing_and_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:18:43.541024+00:00
-- url     : https://prove2.me/submissions/4f992dbe-ba55-4408-a37a-81b4c68e2097

import Mathlib
import Definitions.hex_9c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParametersSpacingAndGap
import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_a2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParametersSpacingAndGapStatement
import Theorems.hex_c2.hex_df.Thm_GlobalTheory_SignedHC_GridData_pi_zero_and_D0_spacing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : GlobalTheory.SignedHC.GridData} {n : ℕ} {lam : Fin (n + 1) → ℝ} {ε : Fin (n + 1) → Bool} {mu : Fin n → ℝ} {ε' : Fin n → Bool} {H : ℝ}, 2 ≤ H → H ≤ G.ga → (∀ i, 2 ≤ i → i < G.k → G.v (i + 1) + 2 ≤ G.v i) → 2 ≤ G.v G.k + G.b 1 → (∀ l, 1 ≤ l → l < G.m → (G.b l : ℝ) + H ≤ G.b (l + 1)) → IsEnum (G.parPi 0) lam ε → IsEnum G.parD0 mu ε' → (∀ a c, a < c → 2 ≤ lam a - lam c) ∧ (∀ a c, a < c → 2 ≤ mu a - mu c) ∧ Formalism.QuantumDeterminants.GapAtLeast ε lam H ∧ Formalism.QuantumDeterminants.GapAtLeast ε' mu H := by
  first | exact @GlobalTheory.SignedHC.GridData.pi_zero_and_D0_spacing | exact GlobalTheory.SignedHC.GridData.pi_zero_and_D0_spacing | (intros; apply GlobalTheory.SignedHC.GridData.pi_zero_and_D0_spacing <;> assumption)
end _root_.GlobalTheory.T
