-- Prove2me | solution 2 for GlobalTheory.CharFlag.subRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:37:46.759485+00:00
-- url     : https://prove2.me/submissions/d71b49d9-3bbe-45d1-a0a8-5807d71b6597

import Mathlib
import Definitions.hex_aa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubRepApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CharFlag
variable {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
theorem solution (π : Representation k Γ V) (S : Submodule k V) (hS : Stab π S) (g : Γ) (x : S) :
    ((subRep π S hS g x : S) : V) = π g x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
