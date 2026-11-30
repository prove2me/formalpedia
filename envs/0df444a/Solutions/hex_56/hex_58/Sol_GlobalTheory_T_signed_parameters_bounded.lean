-- Prove2me | solution 1 for GlobalTheory.T.signed_parameters_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:00:47.927922+00:00
-- url     : https://prove2.me/submissions/ce359aa6-a98d-4a8a-a061-5a4812eaffc2

import Mathlib
import Definitions.hex_fb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedParametersBounded
import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_81.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedParametersBoundedStatement
import Theorems.hex_b4.hex_d5.Thm_GlobalTheory_Twist_parPi_parD0_entries_bounded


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
theorem _root_.solution : ∀ {G : GlobalTheory.SignedHC.GridData} {n : ℕ} {lam : Fin (n + 1) → ℝ} {ε : Fin (n + 1) → Bool} {mu : Fin n → ℝ} {ε' : Fin n → Bool} {B : ℝ}, 0 ≤ G.v G.k → 0 < G.b 1 → ((G.a 0 : ℚ) : ℝ) ≤ B → (G.b G.m : ℝ) ≤ B → IsEnum (G.parPi 0) lam ε → IsEnum G.parD0 mu ε' → (∀ a, |lam a| ≤ B) ∧ ∀ i, |mu i| ≤ B := by
  first | exact @GlobalTheory.Twist.parPi_parD0_entries_bounded | exact GlobalTheory.Twist.parPi_parD0_entries_bounded | (intros; apply GlobalTheory.Twist.parPi_parD0_entries_bounded <;> assumption)
end _root_.GlobalTheory.T
