-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.four_mul_le_sq_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:48:08.71453+00:00
-- url     : https://prove2.me/submissions/ff107569-327a-41b3-a335-b34253af4917

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  cases Nat.decLe b a with
  | isTrue hba =>
    have hd : (a - b) * (a - b) + 4 * (a * b) = (a + b) * (a + b) := by
      have ha : a = b + (a - b) := by omega
      generalize a - b = d at ha ⊢
      subst ha
      have e1 : (b + d) * b = b * b + d * b := Nat.add_mul b d b
      have e2 : (b + d + b) * (b + d + b) = (2 * b + d) * (2 * b + d) := by
        have h : b + d + b = 2 * b + d := by omega
        rw [h]
      have e3 : (2 * b + d) * (2 * b + d) = 4 * (b * b) + 4 * (d * b) + d * d := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (2 * b) d]
        have h1 : 2 * b * (2 * b) = 4 * (b * b) := by
          rw [Nat.mul_assoc 2 b (2 * b), ← Nat.mul_assoc b 2 b, Nat.mul_comm b 2,
              Nat.mul_assoc 2 b b, ← Nat.mul_assoc 2 2 (b * b)]
        have h2 : d * (2 * b) = 2 * (d * b) := by
          rw [← Nat.mul_assoc d 2 b, Nat.mul_comm d 2, Nat.mul_assoc 2 d b]
        rw [h1, h2]
        omega
      rw [e1, e2, e3]
      omega
    omega
  | isFalse hab =>
    have hd : (b - a) * (b - a) + 4 * (a * b) = (a + b) * (a + b) := by
      have hb : b = a + (b - a) := by omega
      generalize b - a = d at hb ⊢
      subst hb
      have e1 : a * (a + d) = a * a + a * d := Nat.mul_add a a d
      have e2 : (a + (a + d)) * (a + (a + d)) = (2 * a + d) * (2 * a + d) := by
        have h : a + (a + d) = 2 * a + d := by omega
        rw [h]
      have e3 : (2 * a + d) * (2 * a + d) = 4 * (a * a) + 4 * (a * d) + d * d := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d (2 * a)]
        have h1 : 2 * a * (2 * a) = 4 * (a * a) := by
          rw [Nat.mul_assoc 2 a (2 * a), ← Nat.mul_assoc a 2 a, Nat.mul_comm a 2,
              Nat.mul_assoc 2 a a, ← Nat.mul_assoc 2 2 (a * a)]
        have h2 : 2 * a * d = 2 * (a * d) := Nat.mul_assoc 2 a d
        rw [h1, h2]
        omega
      rw [e1, e2, e3]
      omega
    omega
