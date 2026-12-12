-- Prove2me | solution 1 for AbelianRamsey.Ur_odd_r_parity_witness
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:27:51.214267+00:00
-- url     : https://prove2.me/submissions/73d496dd-70b4-42ba-89be-d87f0b6f2bf8

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (a : Nat) (ha : 2 ≤ a) :
    let r := 2 * a + 1
    let i := a * (2 * a + 3)
    let m := 2 * a - 1
    ∀ j, j < r → blockWt (UrS r) (i + j * m) m = 1 := by
  intro r i m
  let T := (r - 1) * r
  let P := (r - 1) * (r + 1)
  have hr : r = 2 * a + 1 := rfl
  have hr0 : 0 < r := by omega
  have hm : m + 2 = r := by unfold m; omega
  have hi : i = a * r + 2 * a := by
    unfold i
    rw [hr]
    grind
  have hP : P = T + (r - 1) := Nat.mul_succ _ _
  have hP0 : 0 < P := by omega
  have evalS (j : Nat) (hj : j ≤ r) : UrS r (i + j * m) = a + j := by
    have hb : i + j * m + 2 * j = (a + j) * r + 2 * a := by
      rw [Nat.mul_comm 2 j, Nat.add_assoc, ← Nat.mul_add, hm, hi, Nat.add_mul]
      omega
    change (i + j * m) / P * (r + 1) +
      (if (i + j * m) % P < T then ((i + j * m) % P) / r
       else if (i + j * m) % P = P - 1 then r else r - 1) = a + j
    by_cases h₁ : j < a
    · have hlo : (a + j) * r ≤ i + j * m := by omega
      have hhi : i + j * m < (a + j + 1) * r := by rw [Nat.succ_mul]; omega
      have ht : i + j * m < T :=
        Nat.lt_of_lt_of_le hhi (Nat.mul_le_mul_right r (by omega : a + j + 1 ≤ r - 1))
      have hp : i + j * m < P := by omega
      rw [Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp, if_pos ht, Nat.div_eq_of_lt_le hlo hhi]
      simp
    by_cases h₂ : j ≤ a + 1
    · have hp : i + j * m < P ∧ T ≤ i + j * m ∧
          ((i + j * m = P - 1) ↔ j = a + 1) := by
        by_cases he : j = a
        · rw [show a + j = r - 1 by omega] at hb
          change i + j * m + 2 * j = T + 2 * a at hb
          omega
        · rw [show a + j = r - 1 + 1 by omega, Nat.succ_mul (r - 1) r] at hb
          change i + j * m + 2 * j = T + r + 2 * a at hb
          omega
      rw [Nat.div_eq_of_lt hp.1, Nat.mod_eq_of_lt hp.1, if_neg (Nat.not_lt.mpr hp.2.1),
        Nat.zero_mul, Nat.zero_add]
      split <;> omega
    let q := j - (a + 2)
    have hq : a + j = (r - 1) + 2 + q := by unfold q; omega
    rw [hq, Nat.add_mul, Nat.add_mul, Nat.two_mul r] at hb
    change i + j * m + 2 * j = T + (r + r) + q * r + 2 * a at hb
    let s := i + j * m - P
    have hs : i + j * m = P + s := by unfold s; omega
    have hlo : q * r ≤ s := by omega
    have hhi : s < (q + 1) * r := by rw [Nat.succ_mul]; omega
    have ht : s < T := Nat.lt_of_lt_of_le hhi (Nat.mul_le_mul_right r (by omega : q + 1 ≤ r - 1))
    have hp : s < P := by omega
    rw [hs, Nat.add_div_left _ hP0, Nat.add_mod_left, Nat.mod_eq_of_lt hp,
      Nat.div_eq_of_lt hp, if_pos ht, Nat.div_eq_of_lt_le hlo hhi, Nat.zero_add, Nat.one_mul]
    omega
  intro j hj
  unfold blockWt
  rw [Nat.add_assoc, ← Nat.succ_mul, evalS _ hj, evalS j (by omega)]
  omega
