-- Prove2me | solution 1 for Nikodym.MultiQuad.emb_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:42:00.796219+00:00
-- url     : https://prove2.me/submissions/d902dc8a-898c-471d-8501-3597f53e5b03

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
theorem _root_.solution (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (S : Finset (Fin m)) :
    emb r ε (mono r S) = sgn ε S * Real.sqrt (∏ j ∈ S, (r j : ℝ)) := by
  simp only [mono_eq_prod_gen, map_prod, emb_gen]
  rw [prod_mul_distrib, Real.sqrt_prod S fun _ _ ↦ Nat.cast_nonneg _, ← Int.cast_prod]
  rfl
end Nikodym.MultiQuad
