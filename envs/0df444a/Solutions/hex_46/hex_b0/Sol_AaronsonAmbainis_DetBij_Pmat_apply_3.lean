-- Prove2me | solution 3 for AaronsonAmbainis.DetBij.Pmat_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:46.428086+00:00
-- url     : https://prove2.me/submissions/8682c9d5-a2bb-48a5-ba2a-17f2912eacdf

import Definitions.hex_62.hex_27.Def_AaronsonAmbainis_DetBij_Basic
import Definitions.hex_dd.hex_3c.Def_AaronsonAmbainis_DetBij_Identity
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.DetBij
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (g : Cube ι → Bool) (A : Cube ι → Finset ι) (x w : Ones g) :
    Pmat g A x w
      = if diffSet x.1 w.1 ⊆ A x.1 then ∏ i ∈ diffSet x.1 w.1, -(X i) else 0 := by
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
  | (try unfold Pmat; try unfold diffSet; first | rfl | simp_all | ring | omega | grind | aesop)
