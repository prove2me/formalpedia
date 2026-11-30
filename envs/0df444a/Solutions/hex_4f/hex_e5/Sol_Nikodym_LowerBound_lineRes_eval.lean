-- Prove2me | solution 1 for Nikodym.LowerBound.lineRes_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:04:18.368617+00:00
-- url     : https://prove2.me/submissions/924b113b-82ee-44aa-826e-2194fcf66c2a

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution (f : MvPolynomial (Fin d) K) (a : K) :
    (lineRes b v f).eval a = eval (b + a • v) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, lineRes_X, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
end Nikodym.LowerBound
