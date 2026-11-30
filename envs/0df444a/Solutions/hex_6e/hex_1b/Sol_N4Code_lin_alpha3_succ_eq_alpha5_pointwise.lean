-- Prove2me | solution 1 for N4Code.lin_alpha3_succ_eq_alpha5_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:14.718125+00:00
-- url     : https://prove2.me/submissions/bb2ad748-bf68-44a0-9822-22361773a3cd

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_11.hex_a7.Thm_N4Code_linAlpha5_zero_of_lt_m
import Theorems.hex_f9.hex_a7.Thm_N4Code_linAlpha5_zero_of_ge_n5m
import Theorems.hex_b4.hex_99.Thm_N4Code_lin_alpha3_succ_eq_alpha5
import Theorems.hex_e6.hex_7f.Thm_N4Code_linAlpha3_zero_of_lt_m_eq
import Theorems.hex_b0.hex_42.Thm_N4Code_linAlpha3_zero_of_ge_n5m

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hn56 : n5 ≤ n6) (hn53 : n5 ≤ n3) (heq : n3 = n5 + 1) :
    linAlpha3 (linearCode n3 n5 n6) ⟨0, by omega⟩ (d + 1) =
      linAlpha5 (linearCode n3 n5 n6) ⟨0, by omega⟩ d := by
  have hkm : k = m := by
    have h1 : n5 + n6 = 2 * m := by omega
    have h2 : 2 * k = 2 * m := by omega
    omega
  by_cases hlt : d < m
  · rw [linAlpha3_zero_of_lt_m_eq hn3 hpar hk hm (by omega : d + 1 ≤ m) hkm]
    rw [linAlpha5_zero_of_lt_m hn3 hm hlt]
  · have hge : m ≤ d := by omega
    by_cases hbig : n5 + m ≤ d
    · rw [linAlpha3_zero_of_ge_n5m hn3 hpar hk hm hbig]
      rw [linAlpha5_zero_of_ge_n5m hn3 hpar hk hm hn56 hn53 hbig]
    · have hln : d ≤ n5 + m - 1 := by omega
      by_cases hn5 : 0 < n5
      · exact lin_alpha3_succ_eq_alpha5 hn3 hpar hk hm hge hn56 hn53 hln hn5 heq
      · omega
end N4Code
