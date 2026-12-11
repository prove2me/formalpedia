-- Prove2me | solution 1 for UniversalCommutatorClosureRicci.commutator_closure_strict_cross_leak
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:30:17.556038+00:00
-- url     : https://prove2.me/submissions/0fc040c3-08ef-4bd8-a21c-c21121c45e78

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18
import Theorems.hex_5e.hex_61.Thm_UniversalCommutatorClosureRicci_sq_nonneg
import Theorems.hex_3e.hex_c0.Thm_UniversalCommutatorClosureRicci_sq_pos_of_ne_zero

open UniversalCommutatorClosureRicci

theorem solution (w0 w_rest l0 l_rest : Int)
    (hw0 : 0 < w0) (hwr : 0 ≤ w_rest) (hl0 : l0 ≠ 0) :
    -(w0 * (l0 * l0) + w_rest * (l_rest * l_rest)) < 0 := by
  have h1 : 0 < w0 * (l0 * l0) := Int.mul_pos hw0 (sq_pos_of_ne_zero l0 hl0)
  have h2 : 0 ≤ w_rest * (l_rest * l_rest) := Int.mul_nonneg hwr (sq_nonneg l_rest)
  omega
