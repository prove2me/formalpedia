-- Prove2me | solution 1 for GlobalTheory.T.deg_liftL_and_reg_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:04:28.830015+00:00
-- url     : https://prove2.me/submissions/73f3fcd3-459f-4201-93c5-858d03f3e1cc

import Mathlib
import Definitions.hex_cd.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLDegReg
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLDegRegStatement
import Theorems.hex_57.hex_52.Thm_GlobalTheory_Shin_liftL_deg_reg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q l : ℕ) (L : List (ℕ × ℕ)), 2 ≤ q → 0 < l → (∀ p ∈ L, 0 < p.1 ∧ l ∣ p.1 ∧ Reg q p.1 p.2) → deg (liftL q l L) = deg L ∧ ∀ p ∈ liftL q l L, 0 < p.1 ∧ Reg (q ^ l) p.1 p.2 := by
  first | (exact @GlobalTheory.Shin.liftL_deg_reg) | (exact GlobalTheory.Shin.liftL_deg_reg) | (intros; apply GlobalTheory.Shin.liftL_deg_reg  <;> assumption)
end _root_.GlobalTheory.T
