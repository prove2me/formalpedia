-- Prove2me | solution 1 for Nikodym.MultiQuad.mul_gen_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:00:44.196713+00:00
-- url     : https://prove2.me/submissions/c6fabd07-60a5-4025-b6e8-505fd769ca98

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Theorems.hex_b3.hex_3f.Thm_Nikodym_MultiQuad_gen_mul_mono_of_notMem
import Theorems.hex_22.hex_9b.Thm_Nikodym_MultiQuad_gen_mul_mono_of_mem

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) (j : Fin m) {x : Order r}
    (hx : x ∈ Submodule.span ℤ (Set.range (mono r))) :
    gen r j * x ∈ Submodule.span ℤ (Set.range (mono r)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨S, rfl⟩ := hy
    by_cases hj : j ∈ S
    · rw [gen_mul_mono_of_mem r hj]
      convert Submodule.smul_mem (Submodule.span ℤ (Set.range (mono r))) (r j : ℤ)
        (Submodule.subset_span ⟨S.erase j, rfl⟩) using 1
      rw [zsmul_eq_mul, Int.cast_natCast]
    · rw [gen_mul_mono_of_notMem r hj]
      exact Submodule.subset_span ⟨insert j S, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [zsmul_eq_mul, mul_left_comm, ← zsmul_eq_mul]
    exact Submodule.smul_mem _ a hx
end Nikodym.MultiQuad
