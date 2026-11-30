-- Prove2me | solution 1 for NRR.EMP.weightSum_add_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:56.704357+00:00
-- url     : https://prove2.me/submissions/98394481-2d01-4767-a45c-50aad1c29003

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Theorems.hex_d7.hex_44.Thm_NRR_EMP_normalizeWeight_apply
import Theorems.hex_fb.hex_4a.Thm_NRR_EMP_weightSum_zero
attribute [local simp] NRR.EMP.normalizeWeight_apply
attribute [local simp] NRR.EMP.weightSum_zero

set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution
    (w : Fin n → ℝ) (c : ℝ) :
    EMP.weightSum (fun i => w i + c) =
      EMP.weightSum w + n * c := by
  simp only [weightSum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
end NRR.EMP
