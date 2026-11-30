-- Prove2me | solution 1 for N4Code.choose_ratio_telescope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:41:33.520708+00:00
-- url     : https://prove2.me/submissions/1022f2e0-df92-4375-b999-f34018b809d2

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (n m Δ : ℕ) (h : m + Δ ≤ n) :
    (∏ j ∈ Finset.range Δ, ((Nat.choose n (m + j + 1) : ℚ) / Nat.choose n (m + j))) =
      (Nat.choose n (m + Δ) : ℚ) / Nat.choose n m := by
  induction Δ with
  | zero =>
      simp
      have hc : (Nat.choose n m : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : m ≤ n)).ne'
      rw [div_self hc]
  | succ Δ ih =>
      have hmΔ : m + Δ ≤ n := by omega
      calc
        (∏ j ∈ Finset.range (Δ + 1), ((Nat.choose n (m + j + 1) : ℚ) / Nat.choose n (m + j)))
            = (∏ j ∈ Finset.range Δ, ((Nat.choose n (m + j + 1) : ℚ) / Nat.choose n (m + j))) *
                ((Nat.choose n (m + Δ + 1) : ℚ) / Nat.choose n (m + Δ)) := by
              rw [Finset.prod_range_succ]
        _ = (Nat.choose n (m + Δ) : ℚ) / Nat.choose n m *
              ((Nat.choose n (m + Δ + 1) : ℚ) / Nat.choose n (m + Δ)) := by
              rw [ih hmΔ]
        _ = (Nat.choose n (m + Δ + 1) : ℚ) / Nat.choose n m := by
              have ha : (Nat.choose n (m + Δ) : ℚ) ≠ 0 := by
                exact_mod_cast (Nat.choose_pos (by omega)).ne'
              have hb : (Nat.choose n m : ℚ) ≠ 0 := by
                exact_mod_cast (Nat.choose_pos (by omega : m ≤ n)).ne'
              field_simp [ha, hb]
end N4Code
