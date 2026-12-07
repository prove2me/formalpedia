-- Prove2me | solution 2 for Formalism.BranchingDeterminantCap.bs_zScale_prod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:13:03.623985+00:00
-- url     : https://prove2.me/submissions/ce92df76-38a1-4989-9afb-64b16d321d0e

import Definitions.hex_fc.hex_64.Def_Formalism_BranchSandwichDivisors_StatementW
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
open Formalism.REAL
noncomputable section
open Formalism Formalism.BranchingDeterminantCap
theorem solution (n : ℕ) (t : ℝ) (e : Fin (n + 1) → ℕ) :
    ∏ a, (if a = Fin.last n then (t : ℂ) else 1) ^ e a = (t : ℂ) ^ e (Fin.last n) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
