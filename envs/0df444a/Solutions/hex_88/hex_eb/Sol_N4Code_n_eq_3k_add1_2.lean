-- Prove2me | solution 2 for N4Code.n_eq_3k_add1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:54:30.430364+00:00
-- url     : https://prove2.me/submissions/6d5def6c-f635-4709-8226-bf9e74871067

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
theorem solution {n : ℕ} (h : n % 3 = 1) (_hn1 : 1 ≤ n) :
    n = (n - 1) / 3 + 1 + (n - 1) / 3 + (n - 1) / 3 := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
