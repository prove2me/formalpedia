-- Prove2me | solution 1 for Nikodym.MultiQuad.emb_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:03:30.608579+00:00
-- url     : https://prove2.me/submissions/bcef69a6-958c-422d-8f76-788acf31aa84

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Theorems.hex_c3.hex_b7.Thm_Nikodym_MultiQuad_emb_comp_conj

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (x : Order r) :
    emb r ε x = emb r 1 (conj r ε x) :=
  (RingHom.congr_fun (emb_comp_conj r ε) x).symm
end Nikodym.MultiQuad
