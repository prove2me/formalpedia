-- Prove2me | solution 1 for Nikodym.MultiQuad.reduce_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:08:07.190247+00:00
-- url     : https://prove2.me/submissions/16003ed0-f883-4183-af6d-3ac1be65f64a

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Theorems.hex_21.hex_cd.Thm_Nikodym_MultiQuad_reduce_gen
import Theorems.hex_7e.hex_9f.Thm_Nikodym_MultiQuad_reduce_intCast
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
import Theorems.hex_01.hex_ec.Thm_Nikodym_MultiQuad_mono_eq_prod_gen
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one


attribute [local simp] Nikodym.MultiQuad.reduce_gen
attribute [local simp] Nikodym.MultiQuad.reduce_intCast

set_option autoImplicit true
open MvPolynomial
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) {F : Type*} [Field F] (s : Fin m → F)
    (hs : ∀ j, s j ^ 2 = (r j : F)) (S : Finset (Fin m)) :
    reduce r s hs (mono r S) = ∏ j ∈ S, s j := by
  simp [mono_eq_prod_gen, map_prod, reduce_gen]
end Nikodym.MultiQuad
