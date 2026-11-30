-- Prove2me | solution 1 for Nikodym.MultiQuad.emb_one_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:25:10.981037+00:00
-- url     : https://prove2.me/submissions/5b887502-aa3e-424e-9074-fdeb0423077a

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
import Theorems.hex_a4.hex_ad.Thm_Nikodym_MultiQuad_emb_mono
import Theorems.hex_34.hex_9e.Thm_Nikodym_MultiQuad_exists_repr
import Theorems.hex_2d.hex_33.Thm_Nikodym_MultiQuad_sum_intCast_mul_sqrt_prod_eq_zero
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one



set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) : Function.Injective (emb r 1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := exists_repr r x
  have h : ∑ S, (c S : ℝ) * Real.sqrt (∏ j ∈ S, (r j : ℝ)) = 0 := by
    simpa [map_sum, emb_mono] using hx
  rw [sum_intCast_mul_sqrt_prod_eq_zero hr1 hsq hcop c h]
  simp
end Nikodym.MultiQuad
