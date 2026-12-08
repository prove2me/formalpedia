-- Prove2me | solution 3 for AaronsonAmbainis.DetBij.Qmat_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:42.035364+00:00
-- url     : https://prove2.me/submissions/0f6f6879-dd18-490d-8a8c-3a79d16147fe

import Definitions.hex_62.hex_27.Def_AaronsonAmbainis_DetBij_Basic
import Definitions.hex_dd.hex_3c.Def_AaronsonAmbainis_DetBij_Identity
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.DetBij
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (g : Cube ι → Bool) (A : Cube ι → Finset ι) (x z : Ones g) :
    Qmat g A x z = if Disjoint (agSet x.1 z.1) (A x.1) then agMon x.1 z.1 else 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Qmat; try unfold Disjoint; try unfold agSet; first | rfl | simp_all | ring | omega | grind | aesop)
