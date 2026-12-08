-- Prove2me | solution 2 for NRR.EMP.VariableBody.WeightBox.range_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:28.837685+00:00
-- url     : https://prove2.me/submissions/7760e93f-4e4b-495b-8d13-e14301ce566c

import Mathlib
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
set_option autoImplicit true
open NRR NRR.EMP NRR.EMP.VariableBody
open NRR.EMP.VariableBody.WeightBox
variable {n : ℕ} {M : ℝ}
theorem solution :
    (Set.range fun w : WeightBox n M => (w : Fin n → ℝ)) = {w : Fin n → ℝ | ∀ i, |w i| ≤ M} := by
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
