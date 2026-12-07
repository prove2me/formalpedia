-- Prove2me | solution 2 for NRR.EMP.normalizeWeight_eq_sub_mean
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:01:35.131404+00:00
-- url     : https://prove2.me/submissions/5e7cf4b6-33d0-444b-8f1b-8084271ca188

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP
theorem solution
    (w : Fin n → ℝ) :
    EMP.normalizeWeight w = fun i => w i - EMP.weightMean w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
