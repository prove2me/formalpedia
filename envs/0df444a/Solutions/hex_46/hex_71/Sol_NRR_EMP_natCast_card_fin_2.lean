-- Prove2me | solution 2 for NRR.EMP.natCast_card_fin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:04.729805+00:00
-- url     : https://prove2.me/submissions/0272e27a-a615-470b-a3e5-16c89eb8cf14

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP
theorem solution : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
