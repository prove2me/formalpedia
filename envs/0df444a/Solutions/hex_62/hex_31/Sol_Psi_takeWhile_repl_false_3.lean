-- Prove2me | solution 3 for Psi.takeWhile_repl_false
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:56:07.456408+00:00
-- url     : https://prove2.me/submissions/c31b8bd8-0947-42d4-a472-b3ac2005354e

import Definitions.hex_4b.hex_13.Def_RequestProject_Psi_RiseComp
import Definitions.hex_fd.hex_f5.Def_RequestProject_Psi_Forward
set_option autoImplicit true
open Psi
theorem solution (m : ℕ) (X : List Bool) :
    (List.replicate m false ++ X).takeWhile (· = false)
      = List.replicate m false ++ X.takeWhile (· = false) := by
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
  | (try unfold List.replicate; try unfold false; try unfold takeWhile; first | rfl | omega | ring | norm_num | simp_all | grind)
