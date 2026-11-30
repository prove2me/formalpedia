-- Prove2me | solution 1 for N4Code.linAlpha3_zero_of_ge_n5m
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:50.376907+00:00
-- url     : https://prove2.me/submissions/adbb1a66-b178-49e2-83a1-be0dba797934

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_60.hex_12.Thm_N4Code_linY3_true_weights
import Theorems.hex_bf.hex_43.Thm_N4Code_linAlpha3_eq_two_mul
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hd : n5 + m ≤ d) :
    linAlpha3 (linearCode n3 n5 n6) ⟨0, by omega⟩ (d + 1) = 0 := by
  rw [linAlpha3_eq_two_mul (d + 1) hn3]
  have hcol : linearCode n3 n5 n6 ⟨0, by omega⟩ = col3 := by
    simp [linearCode, hn3]
  have hempty : (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
      linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y ∧ dCode (linearCode n3 n5 n6) y = d + 1 ∧
        y ⟨0, by omega⟩ = true) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨hY, hdC, hyt⟩
    have hw := linY3_true_weights y ⟨0, by omega⟩ hcol hyt hpar hY hdC
    have hw5le : w_i (linearCode n3 n5 n6) 5 y ≤ n5 := by
      simpa [linear_count_5] using (w_i_le_count (linearCode n3 n5 n6) 5 y)
    have hw5ge : w_i (linearCode n3 n5 n6) 5 y ≥ n5 + 1 := by
      have h1 : 2 * w_i (linearCode n3 n5 n6) 5 y ≥ 2 * (d + 1) - n3 - n6 := hw.2.2.1
      omega
    omega
  simp [hempty]
end N4Code
