-- Prove2me | solution 3 for Nikodym.MultiQuad.reduce_intCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:04:00.368157+00:00
-- url     : https://prove2.me/submissions/ee309811-c1ca-4718-b7d9-baaedb356e29

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
set_option autoImplicit true
open MvPolynomial
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
theorem solution (r : Fin m → ℕ) {F : Type*} [Field F] (s : Fin m → F)
    (hs : ∀ j, s j ^ 2 = (r j : F)) (z : ℤ) :
    reduce r s hs z = z := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold reduce; first | rfl | omega | ring | norm_num | simp_all | grind)
