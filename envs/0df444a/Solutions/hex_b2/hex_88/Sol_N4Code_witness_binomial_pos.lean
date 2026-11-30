-- Prove2me | solution 1 for N4Code.witness_binomial_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:15:46.324385+00:00
-- url     : https://prove2.me/submissions/b52b18a2-5c8f-4a9c-9929-ff83d22732ea

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_9b.hex_f7.Thm_N4Code_Even_add_of_iff

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (_hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h36 : count C 3 ≤ count C 6) (_h35 : count C 3 ≤ count C 5)
    (_h6 : 2 ≤ count C 6) :
    0 < Nat.choose (count C 3) ((count C 6) / 2 - (count C 6 - count C 3) / 2) *
        Nat.choose (count C 5) (w5Arg C ((count C 6) / 2)) *
        Nat.choose (count C 6) ((count C 6 - count C 3) / 2 + (count C 3 + count C 6) / 2) := by
  have hsub_even : Even (count C 6 - count C 3) := (Nat.even_sub h36).2 hpar36.symm
  rcases hsub_even with ⟨r, hr⟩
  have hr2 : count C 6 - count C 3 = 2 * r := by omega
  have hdiv_sub : (count C 6 - count C 3) / 2 = r := by
    rw [hr2, Nat.mul_div_right r (by decide : 0 < 2)]
  have hsum_even : Even (count C 3 + count C 6) := Even_add_of_iff hpar36
  rcases hsum_even with ⟨s, hs⟩
  have hs2 : count C 3 + count C 6 = 2 * s := by omega
  have hdiv_sum : (count C 3 + count C 6) / 2 = s := by
    rw [hs2, Nat.mul_div_right s (by decide : 0 < 2)]
  rw [hdiv_sub, hdiv_sum]
  -- |6| factor: C(|6|, r+s) = C(|6|, |6|) = 1
  have h6eq : count C 6 = r + s := by omega
  have hchoose6 : Nat.choose (count C 6) (r + s) = 1 := by
    rw [h6eq]
    exact Nat.choose_self (r + s)
  rw [hchoose6]
  rw [Nat.mul_one]
  -- |3| factor: C(|3|, w6 - r) is a valid central binomial
  obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Nat.even_or_odd (count C 6)
  · have hm2 : count C 6 = 2 * m := by omega
    have h3e : Even (count C 3) := hpar36.mpr ⟨m, hm⟩
    rcases h3e with ⟨j, hj⟩
    have hj2 : count C 3 = 2 * j := by omega
    have hdiv6 : count C 6 / 2 = m := by rw [hm2, Nat.mul_div_right m (by decide : 0 < 2)]
    rw [hdiv6]
    have hjr : m - r = j := by omega
    rw [hjr]
    -- C(2j, j) * C(|5|, w5Arg m) > 0
    have hc3 : 0 < Nat.choose (count C 3) j := by
      rw [hj2]
      exact Nat.choose_pos (by omega : j ≤ 2 * j)
    have hw5 : w5Arg C m ≤ count C 5 := by
      unfold w5Arg
      by_cases h56 : count C 5 ≤ count C 6
      · rw [if_pos h56]
        have hsub5 : Even (count C 6 - count C 5) := (Nat.even_sub h56).2 hpar35.symm
        rcases hsub5 with ⟨u, hu⟩
        have hu2 : count C 6 - count C 5 = 2 * u := by omega
        have hdivu : (count C 6 - count C 5) / 2 = u := by
          rw [hu2, Nat.mul_div_right u (by decide : 0 < 2)]
        rw [hdivu]
        omega
      · rw [if_neg h56]
        have hsub5 : Even (count C 5 - count C 6) :=
          (Nat.even_sub (le_of_lt (lt_of_not_ge h56))).2 hpar35
        rcases hsub5 with ⟨u, hu⟩
        have hu2 : count C 5 - count C 6 = 2 * u := by omega
        have hdivu : (count C 5 - count C 6) / 2 = u := by
          rw [hu2, Nat.mul_div_right u (by decide : 0 < 2)]
        rw [hdivu]
        omega
    have hc5 : 0 < Nat.choose (count C 5) (w5Arg C m) :=
      Nat.choose_pos hw5
    exact mul_pos hc3 hc5
  · have hm2 : count C 6 = 2 * m + 1 := by omega
    have h3o : Odd (count C 3) := by
      rcases Nat.even_or_odd (count C 3) with h3e | h3o
      · exfalso
        exact (Nat.not_even_iff_odd.mpr ⟨m, hm⟩) (hpar36.mp h3e)
      · exact h3o
    rcases h3o with ⟨j, hj⟩
    have hj2 : count C 3 = 2 * j + 1 := by omega
    have hdiv6 : count C 6 / 2 = m := by omega
    rw [hdiv6]
    have hjr : m - r = j := by omega
    rw [hjr]
    have hc3 : 0 < Nat.choose (count C 3) j := by
      rw [hj2]
      exact Nat.choose_pos (by omega : j ≤ 2 * j + 1)
    have hw5 : w5Arg C m ≤ count C 5 := by
      unfold w5Arg
      by_cases h56 : count C 5 ≤ count C 6
      · rw [if_pos h56]
        have hsub5 : Even (count C 6 - count C 5) := (Nat.even_sub h56).2 hpar35.symm
        rcases hsub5 with ⟨u, hu⟩
        have hu2 : count C 6 - count C 5 = 2 * u := by omega
        have hdivu : (count C 6 - count C 5) / 2 = u := by
          rw [hu2, Nat.mul_div_right u (by decide : 0 < 2)]
        rw [hdivu]
        omega
      · rw [if_neg h56]
        have hsub5 : Even (count C 5 - count C 6) :=
          (Nat.even_sub (le_of_lt (lt_of_not_ge h56))).2 hpar35
        rcases hsub5 with ⟨u, hu⟩
        have hu2 : count C 5 - count C 6 = 2 * u := by omega
        have hdivu : (count C 5 - count C 6) / 2 = u := by
          rw [hu2, Nat.mul_div_right u (by decide : 0 < 2)]
        rw [hdivu]
        omega
    have hc5 : 0 < Nat.choose (count C 5) (w5Arg C m) := Nat.choose_pos hw5
    exact mul_pos hc3 hc5
end N4Code
