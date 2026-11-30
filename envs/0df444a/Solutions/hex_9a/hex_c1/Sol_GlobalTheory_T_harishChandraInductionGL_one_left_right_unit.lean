-- Prove2me | solution 1 for GlobalTheory.T.harishChandraInductionGL_one_left_right_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:10:13.672323+00:00
-- url     : https://prove2.me/submissions/ceebe676-893c-43cb-a093-7ce6b6d9ee10

import Mathlib
import Definitions.hex_fe.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLOneLeftRightUnit
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLOneLeftRightUnitStatement
import Theorems.hex_55.hex_d0.Thm_GlobalTheory_Shin_HcUnit_main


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
theorem _root_.solution : ∀ (F : Type) [Field F] [Finite F], ∀ (a : ℕ) (α : GL (Fin a) F → ℂ), IsCl α → hc 0 a (fun _ => 1) α a = α ∧ hc a 0 α (fun _ => 1) a = α := by
  first | (exact @GlobalTheory.Shin.HcUnit.main) | (exact GlobalTheory.Shin.HcUnit.main) | (intros; apply GlobalTheory.Shin.HcUnit.main  <;> assumption)
end _root_.GlobalTheory.T
