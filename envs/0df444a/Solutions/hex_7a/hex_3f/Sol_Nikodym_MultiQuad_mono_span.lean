-- Prove2me | solution 1 for Nikodym.MultiQuad.mono_span
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:09:34.846563+00:00
-- url     : https://prove2.me/submissions/3f8486a0-36a3-4c69-8540-fe695280cbdb

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Theorems.hex_6a.hex_fd.Thm_Nikodym_MultiQuad_mul_gen_mem_span

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) :
    Submodule.span ℤ (Set.range (mono r)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [mk_C, ← mul_one (a : Order r), ← zsmul_eq_mul, ← mono_empty]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨∅, rfl⟩)
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, mul_comm]
    simpa [gen] using mul_gen_mem_span r j hp
end Nikodym.MultiQuad
