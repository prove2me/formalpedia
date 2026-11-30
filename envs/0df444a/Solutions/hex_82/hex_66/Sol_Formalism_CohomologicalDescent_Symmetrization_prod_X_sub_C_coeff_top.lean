-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.prod_X_sub_C_coeff_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:36:28.712556+00:00
-- url     : https://prove2.me/submissions/f8268e35-c971-4b47-ac32-0031e62fba5e

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_0a.hex_76.Thm_Formalism_CohomologicalDescent_Symmetrization_coeff_succ_X_sub_C_mul_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {A : Type*} [Ring A] : ∀ (n : ℕ) (x : Fin n → A),
    (List.ofFn fun j => (X - C (x j) : A[X])).prod.coeff n = 1 ∧
      ∀ a, n < a → (List.ofFn fun j => (X - C (x j) : A[X])).prod.coeff a = 0 := by
  intro n
  induction n with
  | zero =>
    intro x
    refine ⟨by simp, fun a ha => ?_⟩
    rw [List.ofFn_zero, List.prod_nil, coeff_one, if_neg (by omega)]
  | succ n ih =>
    intro x
    rw [List.ofFn_succ, List.prod_cons]
    have h := ih (fun j => x j.succ)
    refine ⟨?_, fun a ha => ?_⟩
    · rw [coeff_succ_X_sub_C_mul_alt, h.1, h.2 (n + 1) (Nat.lt_succ_self n), mul_zero, sub_zero]
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [coeff_succ_X_sub_C_mul_alt, h.2 b (by omega), h.2 (b + 1) (by omega), mul_zero, sub_zero]
end Formalism.CohomologicalDescent.Symmetrization
