-- Prove2me | solution 2 for N4Code.n_eq_3k_sub1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:54:29.956293+00:00
-- url     : https://prove2.me/submissions/59559fe1-104f-4972-8252-500bec758490

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
theorem solution {n : ℕ} (h : n % 3 = 2) :
    n = ((n + 1) / 3) + ((n + 1) / 3) + (((n + 1) / 3) - 1) := by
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
