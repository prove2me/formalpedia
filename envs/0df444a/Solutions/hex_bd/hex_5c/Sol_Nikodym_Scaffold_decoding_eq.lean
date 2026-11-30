-- Prove2me | solution 1 for Nikodym.Scaffold.decoding_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:02:51.054348+00:00
-- url     : https://prove2.me/submissions/04d91097-6f11-4818-b26b-dbbea84f6840

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Theorems.hex_53.hex_0b.Thm_Nikodym_Scaffold_decoding
import Theorems.hex_21.hex_ee.Thm_Nikodym_Scaffold_one_le_norm_emb


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (h : Scaffold b σ φ K₀ K₁) {Q : ℤ} (hQ : 0 < Q) {u u' w w' : R}
    (hx : trace σ ((u + (Q : R) * w) ^ 2) = trace σ ((u' + (Q : R) * w') ^ 2))
    (hw : trace σ (w * ((u' + (Q : R) * w') - (u + (Q : R) * w))) = 0)
    (hsmall : ‖emb σ u‖ + ‖emb σ u'‖ < Q) : w = w' := by
  by_contra hne
  have hne' : w' - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h1 := h.one_le_norm_emb hne'
  have h2 := decoding Q u u' w w' hx hw
  have hQ' : ((|Q| : ℤ) : ℝ) = Q := by rw [abs_of_pos hQ]
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [hQ'] at h2
  nlinarith
end Nikodym.Scaffold
