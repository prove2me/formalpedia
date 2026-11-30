-- Prove2me | solution 1 for NRR.EMP.natCast_card_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:22.947513+00:00
-- url     : https://prove2.me/submissions/d3878e43-5275-4acc-b518-348920332201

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
theorem _root_.solution : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by
  simp
end NRR.EMP
