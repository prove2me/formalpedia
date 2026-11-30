-- Prove2me | solution 1 for Antihydra.twoOrder_dvd_iff
-- status  : ACCEPTED   (prove)
-- author  : @sammas24
-- created : 2026-11-28T16:07:23.238591+00:00
-- url     : https://prove2.me/submissions/8909054e-8245-4763-94e4-ac382567eb26

import Definitions.hex_14.hex_65.Def_AntihydraTwoOrder

set_option autoImplicit false

theorem solution (m : Nat) (hm : 0 < m) (k : Nat) :
    2 ^ k ∣ m ↔ k ≤ Antihydra.twoOrder m := by
  have hall : ∀ m, 0 < m → ∀ k, 2 ^ k ∣ m ↔ k ≤ Antihydra.twoOrder m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hp k
      cases k with
      | zero => simp
      | succ k =>
        have hz : m ≠ 0 := by omega
        by_cases he : m % 2 = 0
        · have hlt : m / 2 < m := by omega
          have hpos : 0 < m / 2 := by omega
          have hrep : m = 2 * (m / 2) := by omega
          have hv : Antihydra.twoOrder m = Antihydra.twoOrder (m / 2) + 1 := by
            rw [Antihydra.twoOrder]
            simp only [hz, if_false, he, if_true]
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
            rw [Nat.pow_succ, Nat.mul_comm]
          constructor
          · rintro ⟨t, ht⟩
            have hc : 2 * (m / 2) = 2 * (2 ^ k * t) := by
              rw [← hrep, ht, hpow, Nat.mul_assoc]
            have hq : 2 ^ k ∣ m / 2 := ⟨t, Nat.mul_left_cancel (by decide) hc⟩
            have := (ih (m / 2) hlt hpos k).mp hq
            rw [hv]
            omega
          · intro h
            have hle : k ≤ Antihydra.twoOrder (m / 2) := by rw [hv] at h; omega
            obtain ⟨t, ht⟩ := (ih (m / 2) hlt hpos k).mpr hle
            exact ⟨t, by rw [hrep, ht, hpow, Nat.mul_assoc]⟩
        · have hv : Antihydra.twoOrder m = 0 := by
            rw [Antihydra.twoOrder]
            simp only [hz, if_false, he]
          constructor
          · rintro ⟨t, ht⟩
            have hrep : m = 2 * (2 ^ k * t) := by
              rw [ht, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
            omega
          · intro h
            rw [hv] at h
            omega
  exact hall m hm k
