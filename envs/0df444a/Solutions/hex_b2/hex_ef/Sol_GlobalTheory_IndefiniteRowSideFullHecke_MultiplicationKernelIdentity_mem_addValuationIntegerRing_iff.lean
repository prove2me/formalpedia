-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity.mem_addValuationIntegerRing_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:07:25.891558+00:00
-- url     : https://prove2.me/submissions/9a6bfb42-4414-4af1-9054-9037238d5bf5

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
variable {C : Type} [Field C]
namespace GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
theorem _root_.solution (v : AddValuation C (WithTop ℝ)) (x : C) : x ∈ Int0 v ↔ 0 ≤ v x := Iff.rfl
end GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
