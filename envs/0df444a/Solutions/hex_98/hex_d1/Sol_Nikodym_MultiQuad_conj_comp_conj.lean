-- Prove2me | solution 1 for Nikodym.MultiQuad.conj_comp_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:49.130653+00:00
-- url     : https://prove2.me/submissions/039ff66d-9dcf-4f72-b794-e417306e8d94

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Theorems.hex_7f.hex_f7.Thm_Nikodym_MultiQuad_ringHom_ext_order
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) (ε δ : Fin m → ℤˣ) :
    (conj r ε).comp (conj r δ) = conj r (ε * δ) := by
  refine ringHom_ext_order fun j ↦ ?_
  simp [conj_gen, map_mul, mul_assoc, Pi.mul_apply, Units.val_mul, mul_left_comm]
end Nikodym.MultiQuad
