-- Prove2me | solution 1 for GlobalTheory.T.finrank_inf_ker_add_one_of_exists_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:17:32.386156+00:00
-- url     : https://prove2.me/submissions/f5ae723d-0631-4adb-b5cc-9d985664aa98

import Mathlib
import Definitions.hex_bc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankInfKerAddOneOfNeZero
import Mathlib
import Definitions.hex_bc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankInfKerAddOneOfNeZeroStatement
import Theorems.hex_3f.hex_6c.Thm_GlobalTheory_finrank_inf_ker_add_one_of_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (r : ℕ) (V : Submodule K (Fin r → K)) (f : (Fin r → K) →ₗ[K] K), (∃ v ∈ V, f v ≠ 0) → Module.finrank K (V ⊓ LinearMap.ker f : Submodule K (Fin r → K)) + 1 = Module.finrank K V := by
  first | exact @GlobalTheory.finrank_inf_ker_add_one_of_ne_zero | exact GlobalTheory.finrank_inf_ker_add_one_of_ne_zero | (intros; apply GlobalTheory.finrank_inf_ker_add_one_of_ne_zero <;> assumption)
end _root_.GlobalTheory.T
