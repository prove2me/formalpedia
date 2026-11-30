-- Prove2me | solution 1 for GlobalTheory.FlagFormDeg.coeff_aeval_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:23:39.178747+00:00
-- url     : https://prove2.me/submissions/cb197207-7271-4158-961c-977d5bc0c8b4

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Theorems.hex_c7.hex_6e.Thm_GlobalTheory_FlagFormDeg_apolar_monomial
import Theorems.hex_8d.hex_0d.Thm_P2M_GlobalTheory_FlagFormDeg_coeff_pderiv__48931e6a297f
import Theorems.hex_89.hex_ae.Thm_GlobalTheory_FlagFormDeg_apolar_X_mul
import Theorems.hex_35.hex_95.Thm_GlobalTheory_FlagFormDeg_apolar_sum_left
import Theorems.hex_1e.hex_45.Thm_GlobalTheory_FlagFormDeg_pderiv_aeval_lin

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
theorem _root_.solution (r : V → MvPolynomial E ℝ) (c : E → V → ℝ) (h : ∀ e x, pderiv e (r x) = C (c e x))
    (h0 : ∀ x, constantCoeff (r x) = 0) (S : Finset E) (P : MvPolynomial V ℝ) :
    (aeval r P).coeff (∑ e ∈ S, Finsupp.single e 1) = apolar P (∏ e ∈ S, ∑ x, C (c e x) * X x) := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, ← C_1, C_apply, apolar_monomial]
    have : constantCoeff (aeval r P) = constantCoeff P := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p y hp => simp [h0]
    simpa [constantCoeff_eq] using this
  | insert e S he ih =>
    have h1 := coeff_pderiv' (aeval r P) e (∑ e ∈ S, Finsupp.single e 1)
    have h2 : (∑ e ∈ S, Finsupp.single e 1 : E →₀ ℕ) e = 0 := by
      rw [Finsupp.finset_sum_apply]
      refine Finset.sum_eq_zero fun f hf => ?_
      rw [Finsupp.single_apply, if_neg]
      rintro rfl
      exact he hf
    rw [h2, pderiv_aeval_lin r e (c e) (h e), ih, apolar_sum_left] at h1
    rw [Finset.sum_insert he, Finset.prod_insert he, add_comm, Finset.sum_mul, map_sum]
    simp only [Nat.cast_zero, zero_add, one_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, C_mul', map_smul, apolar_X_mul, smul_eq_mul]
end GlobalTheory.FlagFormDeg
