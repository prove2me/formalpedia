-- Prove2me | solution 1 for Nikodym.MultiQuad.sum_emb_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:22:19.60974+00:00
-- url     : https://prove2.me/submissions/e92c9808-4ed7-4442-a072-82d9ea51e41b

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Theorems.hex_d2.hex_15.Thm_Nikodym_MultiQuad_monoBasis_apply
import Theorems.hex_0a.hex_9d.Thm_Nikodym_MultiQuad_sgn_empty
import Theorems.hex_15.hex_bb.Thm_Nikodym_MultiQuad_abs_sgn
import Theorems.hex_f7.hex_12.Thm_Nikodym_MultiQuad_sum_sgn_mul_emb
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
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
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    ∑ ε : Fin m → ℤˣ, emb r ε x = 2 ^ m * ((monoBasis hr1 hsq hcop).repr x ∅ : ℝ) := by
  have h := sum_sgn_mul_emb hr1 hsq hcop x ∅
  simpa using h
end Nikodym.MultiQuad
