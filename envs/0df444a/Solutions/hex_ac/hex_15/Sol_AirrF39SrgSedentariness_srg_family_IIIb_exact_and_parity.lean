-- Prove2me | solution 1 for AirrF39SrgSedentariness.srg_family_IIIb_exact_and_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:33:49.575055+00:00
-- url     : https://prove2.me/submissions/792317b7-e52e-40a7-865f-7d325b1619e5

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution (f r : Nat)
    (htr2 : (f + 1 + r) * (f + 1 + r) + f * (r * r) + (f + 1) * ((r + 1) * (r + 1)) =
            (2 * f + 2) * (f + 1 + r)) :
    f = 2 * r * (r + 1) ∧ (2 * r + 1) % 2 = 1 ∧ (f + 2 * r + 2) % 2 = 0 := by
  have hcancel : (f + 1) * f = (f + 1) * (2 * r * (r + 1)) := by
    have hL : (f + 1 + r) * (f + 1 + r) + f * (r * r) + (f + 1) * ((r + 1) * (r + 1)) =
              (f + 1) * f + 2 * (f + 1) + 4 * (f + 1) * r + 2 * (f + 1) * (r * r) := by
      have e1 : (f + 1 + r) * (f + 1 + r) = f * f + 2 * f + 1 + 2 * f * r + 2 * r + r * r := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        have : r * f = f * r := Nat.mul_comm r f
        have : (2 * f) * r = f * r + f * r := by rw [Nat.two_mul, Nat.add_mul]
        omega
      have e2 : (f + 1) * ((r + 1) * (r + 1)) = f * (r * r) + 2 * f * r + f + r * r + 2 * r + 1 := by
        have hsq : (r + 1) * (r + 1) = r * r + r + r + 1 := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        rw [hsq]
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        have : (2 * f) * r = f * r + f * r := by rw [Nat.two_mul, Nat.add_mul]
        omega
      have e3 : (f + 1) * f + 2 * (f + 1) + 4 * (f + 1) * r + 2 * (f + 1) * (r * r) =
                f * f + 3 * f + 2 + 4 * f * r + 4 * r + 2 * f * (r * r) + 2 * (r * r) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        have : (4 * f) * r = f * r + f * r + f * r + f * r := by
          have h4 : 4 * f = f + f + f + f := by omega
          rw [h4]; simp only [Nat.add_mul]
        have : (2 * f) * (r * r) = f * (r * r) + f * (r * r) := by rw [Nat.two_mul, Nat.add_mul]
        have : (2 * 1) * (r * r) = r * r + r * r := by simp [Nat.two_mul]
        omega
      have c4f : 4 * f * r = 2 * f * r + 2 * f * r := by
        have h4 : 4 * f = 2 * f + 2 * f := by omega
        rw [h4, Nat.add_mul]
      have c2f : 2 * f * (r * r) = f * (r * r) + f * (r * r) := by rw [Nat.two_mul, Nat.add_mul]
      omega
    have hR : (2 * f + 2) * (f + 1 + r) =
              2 * ((f + 1) * f) + 2 * (f + 1) + 2 * (f + 1) * r := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      have c1 : (2 * f) * f = f * f + f * f := by rw [Nat.two_mul, Nat.add_mul]
      have c2 : (2 * f) * r = f * r + f * r := by rw [Nat.two_mul, Nat.add_mul]
      have c3 : 2 * (f * f + f) = (f * f + f) + (f * f + f) := Nat.two_mul _
      omega
    have hRHS : (f + 1) * (2 * r * (r + 1)) =
                2 * (f + 1) * (r * r) + 2 * (f + 1) * r := by
      have hm1 : 2 * r * (r + 1) = 2 * (r * r) + 2 * r := by
        simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      rw [hm1, Nat.mul_add]
      have hm2 : (f + 1) * (2 * (r * r)) = 2 * (f + 1) * (r * r) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (f + 1) 2, Nat.mul_assoc, ← Nat.mul_assoc]
      have hm3 : (f + 1) * (2 * r) = 2 * (f + 1) * r := by
        rw [← Nat.mul_assoc, Nat.mul_comm (f + 1) 2, Nat.mul_assoc, ← Nat.mul_assoc]
      omega
    have h4 : 4 * (f + 1) * r = 2 * (f + 1) * r + 2 * (f + 1) * r := by
      have : 4 * (f + 1) = 2 * (f + 1) + 2 * (f + 1) := by omega
      rw [this, Nat.add_mul]
    omega
  have hf_val : f = 2 * r * (r + 1) := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos f) hcancel
  refine ⟨hf_val, by omega, ?_⟩
  rw [hf_val, Nat.mul_assoc]
  omega
