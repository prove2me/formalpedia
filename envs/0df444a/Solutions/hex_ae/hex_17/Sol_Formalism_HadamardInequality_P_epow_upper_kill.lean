-- Prove2me | solution 1 for Formalism.HadamardInequality.P.epow_upper_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:01:13.302413+00:00
-- url     : https://prove2.me/submissions/3bb93d17-38a1-49ce-93de-68e54aa6dea7

import Mathlib
import Definitions.hex_6a.hex_19.Def_Formalism_GelfandTransference_Statement
import Definitions.hex_9c.hex_d8.Def_Formalism_GelfandTransference_GelfandCentral
import Definitions.hex_d8.hex_4a.Def_Formalism_GelfandTransference_HadamardGelfand_Gelfand
import Definitions.hex_f4.hex_0d.Def_Formalism_GelfandTransference_HadamardGelfand_Highest
import Theorems.hex_b6.hex_ba.Thm_Formalism_HadamardInequality_P_comm_epow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open Formalism Formalism.HadamardInequality Formalism.HadamardInequality.P
variable {A : Type} [Ring A] {n : ℕ}
variable {M : Type} [AddCommGroup M] [Module A M]
namespace Formalism.HadamardInequality.P
theorem _root_.solution (E : Fin n → Fin n → A) (hE : GlRel E) (v : M)
    (hv : ∀ a b : Fin n, a < b → E a b • v = 0) :
    ∀ (k : ℕ) (a c : Fin n), a < c → epow E k a c • v = 0 := by
  intro k
  induction k with
  | zero =>
    intro a c hac
    simp [epow, ne_of_lt hac]
  | succ k ih =>
    intro a c hac
    rw [epow, Finset.sum_smul]
    refine Finset.sum_eq_zero (fun e _ => ?_)
    rw [mul_smul]
    by_cases hec : e < c
    · rw [ih e c hec, smul_zero]
    · have hae : a < e := lt_of_lt_of_le hac (not_lt.mp hec)
      have hcomm := comm_epow E hE k e c a e
      simp only [if_true, (ne_of_lt hac).symm, if_false, sub_zero] at hcomm
      have h1 : E a e * epow E k e c = epow E k e c * E a e + epow E k a c := by
        rw [← hcomm]; abel
      rw [← mul_smul, h1, add_smul, mul_smul, hv a e hae, smul_zero, zero_add, ih a c hac]
end Formalism.HadamardInequality.P
