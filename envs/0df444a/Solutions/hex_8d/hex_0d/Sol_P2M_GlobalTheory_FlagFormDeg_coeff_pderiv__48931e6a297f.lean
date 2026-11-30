-- Prove2me | solution 1 for P2M_GlobalTheory_FlagFormDeg_coeff_pderiv__48931e6a297f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:03:59.735184+00:00
-- url     : https://prove2.me/submissions/381842f6-5eca-44fe-8b35-bad9b7d000f4

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagFormDeg
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
omit [Fintype V]
namespace GlobalTheory.FlagFormDeg
theorem _root_.solution (P : MvPolynomial V ℝ) (x : V) (m : V →₀ ℕ) :
    (pderiv x P).coeff m = ((m x : ℝ) + 1) * P.coeff (m + Finsupp.single x 1) := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h : u = m + Finsupp.single x 1
    · subst h
      simp [mul_comm]
    · rw [if_neg h, mul_zero]
      split_ifs with h2
      · by_cases hx : u x = 0
        · simp [hx]
        · exfalso
          apply h
          rw [← h2, tsub_add_cancel_of_le]
          rw [Finsupp.single_le_iff]
          omega
      · rfl
  | add p q hp hq => simp [hp, hq, mul_add]
end GlobalTheory.FlagFormDeg
