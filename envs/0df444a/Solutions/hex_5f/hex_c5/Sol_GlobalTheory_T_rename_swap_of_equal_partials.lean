-- Prove2me | solution 1 for GlobalTheory.T.rename_swap_of_equal_partials
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:41.709589+00:00
-- url     : https://prove2.me/submissions/0bfdb949-62a3-41c2-9978-a2618932f39e

import Mathlib
import Definitions.hex_13.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapOfEqualPartials
import Mathlib
import Definitions.hex_37.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapOfEqualPartialsStatement
import Theorems.hex_97.hex_2e.Thm_GlobalTheory_rename_swap_eq_of_pderiv_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (i i' : Fin (n + 1)) (K : MvPolynomial (Fin (n + 1)) ℝ), pderiv i' K = pderiv i K → rename (Equiv.swap i i') K = K := by
  first | exact @GlobalTheory.rename_swap_eq_of_pderiv_eq | exact GlobalTheory.rename_swap_eq_of_pderiv_eq | (intros; apply GlobalTheory.rename_swap_eq_of_pderiv_eq <;> assumption)
end _root_.GlobalTheory.T
