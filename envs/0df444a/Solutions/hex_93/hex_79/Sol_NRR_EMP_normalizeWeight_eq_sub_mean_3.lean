-- Prove2me | solution 3 for NRR.EMP.normalizeWeight_eq_sub_mean
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:44:09.143439+00:00
-- url     : https://prove2.me/submissions/24d5b0ee-16cc-4ac5-80f0-f99eec4110ba

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP
theorem solution
    (w : Fin n → ℝ) :
    EMP.normalizeWeight w = fun i => w i - EMP.weightMean w := by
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
  | (try unfold EMP.normalizeWeight; try unfold EMP.weightMean; first | rfl | omega | ring | norm_num | simp_all | grind)
