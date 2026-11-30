-- Prove2me | solution 1 for NRR.EMP.normalizeWeight_eq_sub_mean
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:00.826358+00:00
-- url     : https://prove2.me/submissions/a4c37315-396d-481c-b61a-02fe9ba34a6a

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace

set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution
    (w : Fin n → ℝ) :
    EMP.normalizeWeight w = fun i => w i - EMP.weightMean w := rfl
end NRR.EMP
