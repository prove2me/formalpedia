-- Prove2me | solution 2 for GlobalTheory.FiniteOrderUnipotent.end_zero_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:28:27.50969+00:00
-- url     : https://prove2.me/submissions/8eff8401-2c98-4f18-a2fd-a7873cc3a32f

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]
theorem solution (x : A) : (0 : AddMonoid.End A) x = 0 := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
