-- Prove2me | solution 1 for AirrF39SrgSedentariness.srg_family_IIIa_exact_and_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:33:32.894976+00:00
-- url     : https://prove2.me/submissions/e52b2921-71a3-465c-b573-1a14e6d71749

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution (g r : Nat) (hgr : g ≥ r)
    (htr2 : (g - r) * (g - r) + (g + 1) * (r * r) + g * ((r + 1) * (r + 1)) = (2 * g + 2) * (g - r)) :
    g = 2 * r * (r + 1) ∧ (2 * r + 1) % 2 = 1 ∧ (g + 1) % 2 = 1 := by
  let k := g - r
  have hg : g = k + r := by omega
  have htr2' : k * k + (k + r + 1) * (r * r) + (k + r) * ((r + 1) * (r + 1)) =
               (2 * (k + r) + 2) * k := by
    rw [← hg]; exact htr2
  have hcancel : (g + 1) * g = (g + 1) * (2 * r * (r + 1)) := by
    have hL : (k + r + 1) * (k + r) + 2 * (k + r + 1) * (r * r) =
              k * k + (k + r + 1) * (r * r) + (k + r) * ((r + 1) * (r + 1)) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      have c1 : r * k = k * r := Nat.mul_comm r k
      have c2 : k * (r * r) = r * r * k := Nat.mul_comm k (r * r)
      have c3 : (2 * k) * (r * r) = k * (r * r) + k * (r * r) := by rw [Nat.two_mul, Nat.add_mul]
      have c4 : (2 * r) * (r * r) = r * (r * r) + r * (r * r) := by rw [Nat.two_mul, Nat.add_mul]
      have c5 : (2 * 1) * (r * r) = r * r + r * r := by simp [Nat.two_mul]
      have c6 : k * (r * r + r + (r + 1)) = k * (r * r) + k * r + (k * r + k) := by
        simp only [Nat.mul_add, Nat.mul_one]
      have c7 : r * (r * r + r + (r + 1)) = r * (r * r) + r * r + (r * r + r) := by
        simp only [Nat.mul_add, Nat.mul_one]
      omega
    have hR : (2 * (k + r) + 2) * k + 2 * (k + r + 1) * r =
              2 * ((k + r + 1) * (k + r)) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      have c1 : r * k = k * r := Nat.mul_comm r k
      have c2 : (2 * k) * k = k * k + k * k := by rw [Nat.two_mul, Nat.add_mul]
      have c3 : (2 * r) * k = r * k + r * k := by rw [Nat.two_mul, Nat.add_mul]
      have c4 : (2 * k) * r = k * r + k * r := by rw [Nat.two_mul, Nat.add_mul]
      have c5 : (2 * r) * r = r * r + r * r := by rw [Nat.two_mul, Nat.add_mul]
      have c6 : 2 * (k * k + k * r + (r * k + r * r) + (k + r)) =
                (k * k + k * r + (r * k + r * r) + (k + r)) +
                (k * k + k * r + (r * k + r * r) + (k + r)) := Nat.two_mul _
      omega
    have hRHS : (k + r + 1) * (2 * r * (r + 1)) =
                2 * (k + r + 1) * (r * r) + 2 * (k + r + 1) * r := by
      have hm1 : 2 * r * (r + 1) = 2 * (r * r) + 2 * r := by
        simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      rw [hm1, Nat.mul_add]
      have hm2 : (k + r + 1) * (2 * (r * r)) = 2 * (k + r + 1) * (r * r) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (k + r + 1) 2, Nat.mul_assoc, ← Nat.mul_assoc]
      have hm3 : (k + r + 1) * (2 * r) = 2 * (k + r + 1) * r := by
        rw [← Nat.mul_assoc, Nat.mul_comm (k + r + 1) 2, Nat.mul_assoc, ← Nat.mul_assoc]
      omega
    rw [hg]
    omega
  have hg_val : g = 2 * r * (r + 1) := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos g) hcancel
  refine ⟨hg_val, by omega, ?_⟩
  rw [hg_val, Nat.mul_assoc]
  omega
