-- Prove2me | solution 1 for GlobalTheory.optionEquivLeft_pderiv_none_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:24:08.703621+00:00
-- url     : https://prove2.me/submissions/69ede3c3-c2bb-4f96-8c53-cef24fb75d48

import Mathlib
import Definitions.hex_a4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OptionEquivLeftPderivNoneCoeff
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_optionEquivLeft_pderiv_none_gen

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
    ∀ {τ : Type} [DecidableEq τ] (k : ℕ) (s : MvPolynomial (Option τ) ℂ),
      (MvPolynomial.optionEquivLeft ℂ τ (MvPolynomial.pderiv none s)).coeff k =
        ((k : ℂ) + 1) • (MvPolynomial.optionEquivLeft ℂ τ (s)).coeff (k + 1) := by
  intro τ _ k s
  rw [optionEquivLeft_pderiv_none_gen, Polynomial.coeff_derivative, MvPolynomial.smul_eq_C_mul,
    mul_comm]
  congr 1
  simp
end GlobalTheory
