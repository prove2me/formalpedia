-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LR.rowDiv_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:07:30.791464+00:00
-- url     : https://prove2.me/submissions/77682fb7-02d5-420c-ad43-18b206026ecb

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_dd.hex_b5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RowGenDerivative
import Theorems.hex_25.hex_4a.Thm_Formalism_CohomologicalDescent_LR_rowGen_derivative
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution {r n : ℕ} (a b : Fin r) (k : ℕ) (f : MvPolynomial (Fin r × Fin n) ℚ) :
    ((k + 1 : ℕ) : ℚ) • rowDiv ℚ a b (k + 1) f =
      rowDiv ℚ a b k (der r n a b f) - (if a = b then (k : ℚ) • rowDiv ℚ a b k f else 0) := by
  have h := congrArg (fun P => Polynomial.coeff P k) (rowGen_derivative a b f)
  beta_reduce at h
  unfold rowDiv
  rw [← h, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative]
  by_cases hab : a = b
  · simp only [hab, if_true]
    cases k with
    | zero => simp [MvPolynomial.smul_eq_C_mul, mul_comm]
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      simp only [MvPolynomial.smul_eq_C_mul]
      push_cast
      simp only [map_add, map_natCast, map_one]
      ring
  · simp only [hab, if_false, zero_mul, Polynomial.coeff_zero, add_zero, sub_zero, MvPolynomial.smul_eq_C_mul]
    push_cast
    simp only [map_add, map_natCast, map_one]
    ring
end Formalism.CohomologicalDescent.LR
