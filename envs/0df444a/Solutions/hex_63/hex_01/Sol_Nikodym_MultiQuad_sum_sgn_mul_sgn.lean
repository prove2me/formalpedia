-- Prove2me | solution 1 for Nikodym.MultiQuad.sum_sgn_mul_sgn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:01:45.769057+00:00
-- url     : https://prove2.me/submissions/124170ca-4e4d-43ce-b8be-99a06fb800fc

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Theorems.hex_d2.hex_15.Thm_Nikodym_MultiQuad_monoBasis_apply
import Theorems.hex_0a.hex_9d.Thm_Nikodym_MultiQuad_sgn_empty
import Theorems.hex_15.hex_bb.Thm_Nikodym_MultiQuad_abs_sgn
import Theorems.hex_ce.hex_ba.Thm_Nikodym_MultiQuad_sum_sgn
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
import Theorems.hex_f3.hex_11.Thm_Nikodym_MultiQuad_sgn_mul_sgn
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one


attribute [local simp] Nikodym.MultiQuad.monoBasis_apply
attribute [local simp] Nikodym.MultiQuad.sgn_empty
attribute [local simp] Nikodym.MultiQuad.abs_sgn

set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (S T : Finset (Fin m)) :
    ∑ ε : Fin m → ℤˣ, sgn ε S * sgn ε T = if S = T then 2 ^ m else 0 := by
  simp_rw [sgn_mul_sgn]
  rw [sum_sgn]
  simp only [symmDiff_eq_empty]
end Nikodym.MultiQuad
