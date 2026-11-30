-- Prove2me | solution 1 for N4Code.class1_reflection_binomial_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:32:37.044048+00:00
-- url     : https://prove2.me/submissions/8b494bf8-153c-41a6-adc0-9eb2b650f4c8

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_59.hex_76.Thm_N4Code_class1_W3prime_w6_window
import Theorems.hex_75.hex_da.Thm_N4Code_cast_half_sub
import Theorems.hex_6a.hex_0a.Thm_N4Code_choose_product_inequality


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (w3 w6 : ℕ)
    (hpar : Even (count C 3) ↔ Even (count C 6))
    (hle : count C 3 ≤ count C 6) (hpos : 0 < count C 3)
    (hsum : count C 3 + count C 6 + 2 ≤ 2 * (w3 + w6))
    (hdiff : 2 * w6 + count C 3 + 2 ≤ 2 * w3 + count C 6)
    (hw3le : w3 ≤ count C 3) :
    Nat.choose (count C 3) w3 * Nat.choose (count C 6) w6 ≤
      Nat.choose (count C 3) (w6 - (count C 6 - count C 3) / 2) *
        Nat.choose (count C 6) ((count C 6 - count C 3) / 2 + w3) := by
  by_cases hlt : count C 3 < count C 6
  · have hwin := class1_W3prime_w6_window C w3 w6 hsum hdiff hw3le
    have hsub_even : Even (count C 6 - count C 3) := by
      exact (Nat.even_sub hle).2 hpar.symm
    rcases hsub_even with ⟨k, hk⟩
    have hceq : count C 6 = count C 3 + 2 * k := by omega
    have hw6lo : (count C 6 - count C 3) / 2 ≤ w6 := by
      rw [hk, ← two_mul k, Nat.mul_div_right k (by decide : 0 < 2)]
      have hwin1' : count C 6 + 2 ≤ count C 3 + 2 * w6 := hwin.1
      rw [hceq] at hwin1'
      omega
    have hsubcast : (((count C 6 - count C 3) / 2 : ℕ) : ℚ) =
        ((count C 6 : ℚ) - count C 3) / 2 := by
      exact cast_half_sub (count C 6) (count C 3) hle hpar.symm
    let v1 : ℚ := (w3 : ℚ) - (count C 3 : ℚ) / 2
    let v2 : ℚ := (w6 : ℚ) - (count C 6 : ℚ) / 2
    have hbound : (count C 3 : ℚ) / 2 ≥ |v1| := by
      apply abs_le.mpr
      constructor
      · dsimp [v1]
        have hw3q : (0 : ℚ) ≤ w3 := by exact_mod_cast (Nat.zero_le w3)
        nlinarith
      · dsimp [v1]
        have hw3leq : (w3 : ℚ) ≤ count C 3 := by exact_mod_cast hw3le
        nlinarith
    have hv1_ge_v2 : v2 + 1 ≤ v1 := by
      dsimp [v1, v2]
      have hdiffq : (2 : ℚ) * w6 + count C 3 + 2 ≤ (2 : ℚ) * w3 + count C 6 := by
        exact_mod_cast hdiff
      nlinarith
    have hv1_ge_negv2 : -v2 + 1 ≤ v1 := by
      dsimp [v1, v2]
      have hsumq : (count C 3 : ℚ) + count C 6 + 2 ≤ 2 * (w3 : ℚ) + 2 * (w6 : ℚ) := by
        simpa [Nat.cast_add, mul_add] using (by exact_mod_cast hsum :
          (count C 3 : ℚ) + count C 6 + 2 ≤ 2 * ((w3 + w6 : ℕ) : ℚ))
      nlinarith
    have hord : |v1| > |v2| := by
      have hlt2 : |v2| < v1 := by
        rw [abs_lt]
        constructor
        · nlinarith [hv1_ge_negv2]
        · nlinarith [hv1_ge_v2]
      have hv1_nonneg : 0 ≤ v1 := by
        exact le_of_lt (lt_of_le_of_lt (abs_nonneg v2) hlt2)
      rw [abs_of_nonneg hv1_nonneg]
      exact hlt2
    have ha : (count C 6 : ℚ) / 2 + v1 = ((count C 6 - count C 3) / 2 + w3 : ℕ) := by
      dsimp [v1]
      rw [Nat.cast_add, hsubcast]
      ring
    have hb : (count C 3 : ℚ) / 2 + v2 = (w6 - (count C 6 - count C 3) / 2 : ℕ) := by
      dsimp [v2]
      rw [Nat.cast_sub hw6lo, hsubcast]
      ring
    have hc : (count C 6 : ℚ) / 2 + v2 = (w6 : ℕ) := by
      dsimp [v2]
      ring
    have hd : (count C 3 : ℚ) / 2 + v1 = (w3 : ℕ) := by
      dsimp [v1]
      ring
    have hterm := choose_product_inequality (n1 := count C 6) (n2 := count C 3)
        (v1 := v1) (v2 := v2)
        (a := (count C 6 - count C 3) / 2 + w3)
        (b := w6 - (count C 6 - count C 3) / 2)
        (c := w6) (d := w3)
        hlt hpos hpar.symm hbound hord ha hb hc hd
    exact (by simpa [Nat.mul_comm] using le_of_lt hterm)
  · have heq : count C 3 = count C 6 := by omega
    rw [heq]
    rw [Nat.sub_self, Nat.zero_div, Nat.sub_zero, Nat.zero_add]
    exact le_of_eq (Nat.mul_comm _ _)
end N4Code
