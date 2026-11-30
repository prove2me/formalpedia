-- Prove2me | solution 1 for N4Code.lin_alpha3_succ_ge_alpha5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:46:56.594344+00:00
-- url     : https://prove2.me/submissions/651b78a3-3225-4951-bce3-4a09c479123c

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_3a.hex_d7.Thm_N4Code_linAlpha3_closed
import Theorems.hex_b3.hex_a6.Thm_N4Code_linAlpha5_closed
import Theorems.hex_6a.hex_0a.Thm_N4Code_choose_product_inequality

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hge : m ≤ d) (hn56 : n5 ≤ n6) (hn53 : n5 ≤ n3)
    (hln : d ≤ n5 + m - 1) (hn5 : 0 < n5) (hgt : n5 + 1 < n3)
    (hpar35 : Even (n3 - 1) ↔ Even n5) :
    linAlpha3 (linearCode n3 n5 n6) ⟨0, by omega⟩ (d + 1) ≥
      linAlpha5 (linearCode n3 n5 n6) ⟨0, by omega⟩ d := by
  have hkmlt : k < m := by
    have h1 : 2 * (m - k) ≥ 1 := by omega
    omega
  have hkd : k ≤ d := by omega
  have hge3 : 2 * (d + 1) ≥ n3 + n5 := by
    have h1 : 2 * m + 2 ≤ 2 * (d + 1) := by omega
    have h2 : n3 + n5 + 1 ≤ 2 * m + 2 := by omega
    omega
  have hmd : m ≤ d + 1 := by omega
  have hln3 : d + 1 ≤ n5 + m := by omega
  rw [linAlpha3_closed (n3 := n3) (n5 := n5) (n6 := n6) (d := d) (k := k) (m := m)
    hn3 hpar hk hm hge3 hn56 hn53 hmd hln3 hkd]
  rw [linAlpha5_closed (n3 := n3) (n5 := n5) (n6 := n6) (d := d) (k := k) (m := m)
    hn3 hpar hk hm hge hn56 hn53 hln]
  have hmq : (n3 : ℚ) + n6 = 2 * m + 1 := by exact_mod_cast hm
  have hkq : (n5 : ℚ) + n6 = 2 * k := by exact_mod_cast hk
  have hS : (∑ w ∈ Finset.Icc (d + 1 - m) (n5 + m - (d + 1)),
        Nat.choose (n3 - 1) (d - k) * (Nat.choose n5 w * Nat.choose n6 (k - w))) ≥
      (∑ w ∈ Finset.Icc (d + 1 - m) (n5 + m - (d + 1)),
        Nat.choose (n3 - 1) (w + m - k) * (Nat.choose n5 (d - m) * Nat.choose n6 (k - w))) := by
    by_cases hne : d + 1 - m ≤ n5 + m - (d + 1)
    · apply Finset.sum_le_sum
      intro w hw
      have hwrange : d + 1 - m ≤ w ∧ w ≤ n5 + m - (d + 1) := (Finset.mem_Icc.mp hw)
      let v1 : ℚ := (d : ℚ) - m - (n5 : ℚ) / 2
      let v2 : ℚ := (w : ℚ) - (n5 : ℚ) / 2
      have hde : (d : ℚ) ≤ (m : ℚ) + (n5 : ℚ) / 2 - 1 := by
        have h2d : 2 * (d : ℚ) + 2 ≤ (n5 : ℚ) + 2 * m := by
          have h2dn : 2 * d + 2 ≤ n5 + 2 * m := by omega
          exact_mod_cast h2dn
        linarith
      have hv1neg : v1 < 0 := by
        dsimp [v1]
        linarith [hde]
      have hv1abs : |v1| = (m : ℚ) + (n5 : ℚ) / 2 - d := by
        rw [abs_of_neg hv1neg]
        dsimp [v1]
        ring
      have hb1 : -((n5 : ℚ) / 2) ≤ v1 := by
        dsimp [v1]
        have hgeq : (m : ℚ) ≤ d := by exact_mod_cast hge
        linarith
      have hb2 : v1 ≤ (n5 : ℚ) / 2 := by
        dsimp [v1]
        have hdn : d ≤ n5 + m := by omega
        have hdnq : (d : ℚ) ≤ (n5 : ℚ) + m := by exact_mod_cast hdn
        linarith
      have hbound : (n5 : ℚ) / 2 ≥ |v1| := abs_le.mpr ⟨hb1, hb2⟩
      have hwU : (w : ℚ) ≤ (n5 : ℚ) + m - d - 1 := by
        have hwUn : w ≤ n5 + m - (d + 1) := hwrange.2
        have hle : d + 1 ≤ n5 + m := by omega
        have hcast : ((n5 + m - (d + 1) : ℕ) : ℚ) = (n5 : ℚ) + m - d - 1 := by
          rw [Nat.cast_sub hle]
          push_cast
          ring
        have hwUn' : (w : ℚ) ≤ ((n5 + m - (d + 1) : ℕ) : ℚ) := by exact_mod_cast hwUn
        rwa [hcast] at hwUn'
      have hwLq : (d : ℚ) + 1 - m ≤ w := by
        have hwL : (d + 1 - m : ℕ) ≤ w := hwrange.1
        have hleL : m ≤ d + 1 := hmd
        have hcastL : ((d + 1 - m : ℕ) : ℚ) = (d : ℚ) + 1 - m := by
          rw [Nat.cast_sub hleL]
          push_cast
          ring
        have h' : ((d + 1 - m : ℕ) : ℚ) ≤ w := by exact_mod_cast hwL
        rwa [hcastL] at h'
      have hw1 : w - (n5 : ℚ) / 2 < (m : ℚ) + (n5 : ℚ) / 2 - d := by
        linarith [hwU]
      have hw2' : -((m : ℚ) + (n5 : ℚ) / 2 - d) < w - (n5 : ℚ) / 2 := by
        linarith [hwLq]
      have hord : |v1| > |v2| := by
        rw [hv1abs]
        dsimp [v2]
        exact abs_lt.mpr ⟨hw2', hw1⟩
      have ha : ((n3 - 1 : ℕ) : ℚ) / 2 + v1 = (d - k : ℕ) := by
        dsimp [v1]
        rw [Nat.cast_sub hkd]
        rw [Nat.cast_sub (by omega : 1 ≤ n3)]
        have hmq : (n3 : ℚ) = 2 * m + 1 - n6 := by
          have h : (n3 : ℚ) + n6 = 2 * m + 1 := by exact_mod_cast hm
          linarith
        have hkq : (n5 : ℚ) = 2 * k - n6 := by
          have h : (n5 : ℚ) + n6 = 2 * k := by exact_mod_cast hk
          linarith
        rw [hmq, hkq]
        push_cast
        ring
      have hb : (n5 : ℚ) / 2 + v2 = (w : ℕ) := by
        dsimp [v2]
        ring_nf
      have hc : ((n3 - 1 : ℕ) : ℚ) / 2 + v2 = (w + m - k : ℕ) := by
        dsimp [v2]
        have hwmk : k ≤ w + m := by omega
        rw [Nat.cast_sub hwmk]
        rw [Nat.cast_sub (by omega : 1 ≤ n3)]
        have hmq : (n3 : ℚ) = 2 * m + 1 - n6 := by
          have h : (n3 : ℚ) + n6 = 2 * m + 1 := by exact_mod_cast hm
          linarith
        have hkq : (n5 : ℚ) = 2 * k - n6 := by
          have h : (n5 : ℚ) + n6 = 2 * k := by exact_mod_cast hk
          linarith
        rw [hmq, hkq]
        push_cast
        ring
      have hdd : (n5 : ℚ) / 2 + v1 = (d - m : ℕ) := by
        dsimp [v1]
        rw [Nat.cast_sub hge]
        ring
      have hterm := choose_product_inequality (n1 := n3 - 1) (n2 := n5) (v1 := v1) (v2 := v2)
        (a := d - k) (b := w) (c := w + m - k) (d := d - m)
        (by omega : n3 - 1 > n5) hn5 hpar35 hbound hord ha hb hc hdd
      exact (by simpa [mul_assoc] using
        Nat.mul_le_mul_right (Nat.choose n6 (k - w)) (le_of_lt hterm))
    · have hempty : Finset.Icc (d + 1 - m) (n5 + m - (d + 1)) = ∅ := by
        rw [Finset.Icc_eq_empty_iff]
        omega
      simp [hempty]
  have hSle : (∑ w ∈ Finset.Icc (d + 1 - m) (n5 + m - (d + 1)),
        Nat.choose (n3 - 1) (w + m - k) * (Nat.choose n5 (d - m) * Nat.choose n6 (k - w))) ≤
      (∑ w ∈ Finset.Icc (d + 1 - m) (n5 + m - (d + 1)),
        Nat.choose (n3 - 1) (d - k) * (Nat.choose n5 w * Nat.choose n6 (k - w))) := hS
  omega
end N4Code
