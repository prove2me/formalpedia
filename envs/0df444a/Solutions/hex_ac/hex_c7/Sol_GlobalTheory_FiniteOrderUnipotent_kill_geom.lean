-- Prove2me | solution 1 for GlobalTheory.FiniteOrderUnipotent.kill_geom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:54:46.980389+00:00
-- url     : https://prove2.me/submissions/f09ee4a2-a6c5-4f0b-871a-1eaffd968f93

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
import Theorems.hex_06.hex_7c.Thm_GlobalTheory_FiniteOrderUnipotent_comm_geom
import Theorems.hex_3a.hex_82.Thm_GlobalTheory_FiniteOrderUnipotent_kill_mul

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
namespace GlobalTheory.FiniteOrderUnipotent
theorem _root_.solution {g r : ℕ} (C : AddMonoid.End A) (s : ℕ)
    (h : ∀ x : A, g • x = 0 → ((C - 1) ^ r) x = 0) :
    ∀ x : A, g • x = 0 → ((C ^ s - 1) ^ r) x = 0 := by
  rw [← mul_geom_sum]
  exact kill_mul _ _ (comm_geom C s) h
end GlobalTheory.FiniteOrderUnipotent
