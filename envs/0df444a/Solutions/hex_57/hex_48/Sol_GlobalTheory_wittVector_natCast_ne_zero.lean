-- Prove2me | solution 1 for GlobalTheory.wittVector_natCast_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:36:43.354555+00:00
-- url     : https://prove2.me/submissions/b7c91b1a-db64-4413-b5ba-ac791be39eeb

import Mathlib
import Definitions.hex_77.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatLiftModPSqPerfectField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] : (p : WittVector p k) ≠ 0 := by
  intro h
  have := WittVector.coeff_p_pow p k 1
  rw [pow_one, h] at this
  simp at this
end GlobalTheory
