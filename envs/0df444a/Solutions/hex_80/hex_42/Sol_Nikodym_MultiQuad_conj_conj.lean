-- Prove2me | solution 1 for Nikodym.MultiQuad.conj_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:48:52.632146+00:00
-- url     : https://prove2.me/submissions/66657f82-ca1e-4d29-94b9-d33e56499763

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_98.hex_d1.Thm_Nikodym_MultiQuad_conj_comp_conj
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (x : Order r) :
    conj r ε (conj r ε x) = x := by
  have hε : ε * ε = 1 := funext fun j ↦ Int.units_mul_self (ε j)
  simpa [hε, conj_one] using RingHom.congr_fun (conj_comp_conj r ε ε) x
end Nikodym.MultiQuad
