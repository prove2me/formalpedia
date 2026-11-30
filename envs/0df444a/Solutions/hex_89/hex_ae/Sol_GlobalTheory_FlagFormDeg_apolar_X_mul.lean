-- Prove2me | solution 1 for GlobalTheory.FlagFormDeg.apolar_X_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:14:09.586023+00:00
-- url     : https://prove2.me/submissions/d9942071-ed61-4b2e-926e-22039c2c0682

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Theorems.hex_c7.hex_6e.Thm_GlobalTheory_FlagFormDeg_apolar_monomial
import Theorems.hex_8d.hex_0d.Thm_P2M_GlobalTheory_FlagFormDeg_coeff_pderiv__48931e6a297f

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
namespace GlobalTheory.FlagFormDeg
theorem _root_.solution (P Q : MvPolynomial V ℝ) (x : V) :
    apolar P (X x * Q) = apolar (pderiv x P) Q := by
  induction Q using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [X, monomial_mul, apolar_monomial, apolar_monomial, coeff_pderiv', one_mul, add_comm (Finsupp.single x 1) u]
    have : (∏ y, (((u + Finsupp.single x 1 : V →₀ ℕ) y).factorial : ℝ)) =
        (∏ y, ((u y).factorial : ℝ)) * ((u x : ℝ) + 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
      have h2 : ∏ y ∈ Finset.univ.erase x, (((u + Finsupp.single x 1 : V →₀ ℕ) y).factorial : ℝ) =
          ∏ y ∈ Finset.univ.erase x, ((u y).factorial : ℝ) := by
        refine Finset.prod_congr rfl fun y hy => ?_
        have := Finset.ne_of_mem_erase hy
        simp [Finsupp.single_apply, this.symm]
      rw [h2]
      simp [Nat.factorial_succ]
      ring
    rw [this]
    ring
  | add p q hp hq => simp [hp, hq, mul_add]
end GlobalTheory.FlagFormDeg
