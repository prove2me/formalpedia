-- Prove2me | solution 1 for Nikodym.MultiQuad.gen_mul_mono_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:00:53.610147+00:00
-- url     : https://prove2.me/submissions/f29f8d82-389c-4938-8ffa-440b597dd863

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Theorems.hex_01.hex_ec.Thm_Nikodym_MultiQuad_mono_eq_prod_gen

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) {j : Fin m} {S : Finset (Fin m)}
    (hj : j ∉ S) : gen r j * mono r S = mono r (insert j S) := by
  simp [mono_eq_prod_gen, prod_insert hj]
end Nikodym.MultiQuad
