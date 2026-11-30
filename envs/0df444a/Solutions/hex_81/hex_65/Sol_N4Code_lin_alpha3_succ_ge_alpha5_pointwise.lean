-- Prove2me | solution 1 for N4Code.lin_alpha3_succ_ge_alpha5_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:47:50.449948+00:00
-- url     : https://prove2.me/submissions/af7e4dd7-ef1a-43b3-8a6c-8447879affc9

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_11.hex_a7.Thm_N4Code_linAlpha5_zero_of_lt_m
import Theorems.hex_f9.hex_a7.Thm_N4Code_linAlpha5_zero_of_ge_n5m
import Theorems.hex_8a.hex_6b.Thm_N4Code_lin_alpha3_succ_ge_alpha5

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hn56 : n5 ≤ n6) (hn53 : n5 ≤ n3) (hgt : n5 + 1 < n3)
    (hpar35 : Even (n3 - 1) ↔ Even n5) :
    linAlpha3 (linearCode n3 n5 n6) ⟨0, by omega⟩ (d + 1) ≥
      linAlpha5 (linearCode n3 n5 n6) ⟨0, by omega⟩ d := by
  by_cases hlt : d < m
  · rw [linAlpha5_zero_of_lt_m hn3 hm hlt]
    exact Nat.zero_le _
  · have hge : m ≤ d := by omega
    by_cases hbig : n5 + m ≤ d
    · rw [linAlpha5_zero_of_ge_n5m hn3 hpar hk hm hn56 hn53 hbig]
      exact Nat.zero_le _
    · have hln : d ≤ n5 + m - 1 := by omega
      by_cases hn5 : 0 < n5
      · exact lin_alpha3_succ_ge_alpha5 hn3 hpar hk hm hge hn56 hn53 hln hn5 hgt hpar35
      · omega
end N4Code
