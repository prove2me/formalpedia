-- Prove2me | solution 1 for Nikodym.LowerBound.finrank_quotient_pointIdeal_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:32:00.995055+00:00
-- url     : https://prove2.me/submissions/1002275d-265b-46d0-860f-0d95e2b4ba27

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Theorems.hex_3a.hex_1d.Thm_Nikodym_LowerBound_finrank_quotient_pow_idealOfVars

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)
namespace Nikodym.LowerBound
theorem _root_.solution {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank K (MvPolynomial (Fin d) K ⧸ pointIdeal x ^ r) = (r - 1 + d).choose d := by
  rw [← finrank_quotient_pow_idealOfVars (K := K) (d := d) hr]
  exact (Ideal.quotientEquivAlg _ _ (translate x)
    (pointIdeal_pow_eq_map x r)).toLinearEquiv.finrank_eq.symm
end Nikodym.LowerBound
