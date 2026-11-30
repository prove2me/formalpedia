-- Prove2me | solution 1 for Nikodym.LowerBound.jetDim_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:39:35.790229+00:00
-- url     : https://prove2.me/submissions/0b20c81a-11c9-4747-9b2b-2fef5ee4f5fb

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Theorems.hex_55.hex_ab.Thm_Nikodym_LowerBound_finrank_quotient_pointIdeal_pow

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)
namespace Nikodym.LowerBound
theorem _root_.solution {r : ℕ} (hr : 1 ≤ r) :
    jetDim (⊥ : Ideal (MvPolynomial (Fin d) K)) x r = (r - 1 + d).choose d := by
  rw [jetDim, ← finrank_quotient_pointIdeal_pow x hr]
  exact (Ideal.quotientEquivAlgOfEq K (jetIdeal_bot x r)).toLinearEquiv.finrank_eq
end Nikodym.LowerBound
