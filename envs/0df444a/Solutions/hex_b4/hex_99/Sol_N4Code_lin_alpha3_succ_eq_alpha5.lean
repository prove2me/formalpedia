-- Prove2me | solution 1 for N4Code.lin_alpha3_succ_eq_alpha5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:41:31.412475+00:00
-- url     : https://prove2.me/submissions/b1497b6e-615d-4e6f-9edb-497939f1247f

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_3a.hex_d7.Thm_N4Code_linAlpha3_closed
import Theorems.hex_b3.hex_a6.Thm_N4Code_linAlpha5_closed

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hge : m ≤ d) (hn56 : n5 ≤ n6) (hn53 : n5 ≤ n3)
    (hln : d ≤ n5 + m - 1) (hn5 : 0 < n5) (heq : n3 = n5 + 1) :
    linAlpha3 (linearCode n3 n5 n6) ⟨0, by omega⟩ (d + 1) =
      linAlpha5 (linearCode n3 n5 n6) ⟨0, by omega⟩ d := by
  have hkm : k = m := by
    have h1 : n5 + n6 = 2 * m := by omega
    have h2 : 2 * k = 2 * m := by omega
    omega
  have hkd : k ≤ d := by omega
  have hge3 : 2 * (d + 1) ≥ n3 + n5 := by
    have h1 : 2 * m + 2 ≤ 2 * (d + 1) := by omega
    have h2 : n3 + n5 + 1 ≤ 2 * m + 2 := by omega
    omega
  have hmd : m ≤ d + 1 := by omega
  have hln3 : d + 1 ≤ n5 + m := by
    omega
  rw [linAlpha3_closed (n3 := n3) (n5 := n5) (n6 := n6) (d := d) (k := k) (m := m)
    hn3 hpar hk hm hge3 hn56 hn53 hmd hln3 hkd]
  rw [linAlpha5_closed (n3 := n3) (n5 := n5) (n6 := n6) (d := d) (k := k) (m := m)
    hn3 hpar hk hm hge hn56 hn53 hln]
  apply congrArg (fun x : ℕ => 2 * x)
  apply Finset.sum_congr rfl
  intro w hw
  have hn3m1 : n3 - 1 = n5 := by omega
  have hwmm : w + m - m = w := by omega
  rw [hn3m1, hkm]
  rw [hwmm]
  ring
end N4Code
