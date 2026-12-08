-- Prove2me | solution 3 for NRR.EMP.natCast_card_fin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:08.771483+00:00
-- url     : https://prove2.me/submissions/bc5d0158-19e6-46e5-ba4e-ffe321c266fa

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP
theorem solution : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by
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
