-- Prove2me | solution 1 for Nikodym.MultiQuad.sgn_eq_one_or
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:25:38.855969+00:00
-- url     : https://prove2.me/submissions/812d610e-94f5-40d5-a16a-0f7477f5fd43

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Theorems.hex_d2.hex_15.Thm_Nikodym_MultiQuad_monoBasis_apply
import Theorems.hex_0a.hex_9d.Thm_Nikodym_MultiQuad_sgn_empty
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one


attribute [local simp] Nikodym.MultiQuad.monoBasis_apply
attribute [local simp] Nikodym.MultiQuad.sgn_empty

set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (ε : Fin m → ℤˣ) (S : Finset (Fin m)) :
    sgn ε S = 1 ∨ sgn ε S = -1 := by
  have h : sgn ε S = ((∏ j ∈ S, ε j : ℤˣ) : ℤ) := by simp [sgn, Units.coe_prod]
  rw [h]
  rcases Int.units_eq_one_or (∏ j ∈ S, ε j) with h1 | h1 <;> simp [h1]
end Nikodym.MultiQuad
