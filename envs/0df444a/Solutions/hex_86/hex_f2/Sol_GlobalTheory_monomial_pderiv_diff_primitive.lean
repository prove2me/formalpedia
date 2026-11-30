-- Prove2me | solution 1 for GlobalTheory.monomial_pderiv_diff_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:38:09.92809+00:00
-- url     : https://prove2.me/submissions/a56a58ee-a521-4e06-920b-7bd70034edcf

import Mathlib
import Definitions.hex_13.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialPderivDifferencePrimitiveExists
import Theorems.hex_bc.hex_b4.Thm_GlobalTheory_monomial_pderiv_difference_primitive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (n : ℕ) (i i' : Fin (n + 1)), i ≠ i' → ∀ (α : Fin (n + 1) →₀ ℕ) (c : ℝ),
      ∃ J₁ R : MvPolynomial (Fin (n + 1)) ℝ, pderiv i' J₁ - pderiv i J₁ = monomial α c ∧
        J₁ = (-(1 / ((α i : ℝ) + 1))) • (X i * monomial α c) + R ∧
        ∀ β ∈ R.support, β i' < α i' ∧ ∀ j, j ≠ i → j ≠ i' → β j = α j :=
  fun n i i' h α c => monomial_pderiv_difference_primitive n i i' h _ α c rfl
end GlobalTheory
