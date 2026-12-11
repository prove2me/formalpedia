-- Prove2me | solution 1 for YM183.multistar_psd_term1_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:44:10.214673+00:00
-- url     : https://prove2.me/submissions/89afb609-e008-41fd-a018-816578910508

import Theorems.hex_23.hex_84.Thm_YM183_nat_add_le_add_c
import Theorems.hex_f2.hex_1a.Thm_YM183_nat_add_le_add_left_c
import Theorems.hex_44.hex_c0.Thm_YM183_nat_add_mul_c
import Theorems.hex_9c.hex_44.Thm_YM183_nat_mul_assoc_c
import Theorems.hex_07.hex_43.Thm_YM183_nat_mul_le_mul_left_c
import Theorems.hex_23.hex_1a.Thm_YM183_nat_mul_le_mul_right_c

open YM183

theorem solution
    (D x y mu1 mu11 : Nat)
    (h1 : mu1 ≤ D)
    (h11 : mu11 ≤ D) :
    (D * (x * x + 2 * (y * y)) + 4 * mu1 * (x * y) + 2 * mu11 * (y * y) ≤ D * ((x + 2 * y) * (x + 2 * y))) ∧
    (D * (2 * (y * y)) + 2 * mu11 * (y * y) ≤ D * ((2 * y) * (2 * y))) ∧
    (D * (x * x + y * y) + 2 * mu1 * (x * y) ≤ D * ((x + y) * (x + y))) := by
  have hxy4 : 4 * mu1 * (x * y) ≤ 4 * D * (x * y) :=
    nat_mul_le_mul_right_c (4 * mu1) (4 * D) (x * y) (nat_mul_le_mul_left_c 4 mu1 D h1)
  have hxy2 : 2 * mu1 * (x * y) ≤ 2 * D * (x * y) :=
    nat_mul_le_mul_right_c (2 * mu1) (2 * D) (x * y) (nat_mul_le_mul_left_c 2 mu1 D h1)
  have hyy2 : 2 * mu11 * (y * y) ≤ 2 * D * (y * y) :=
    nat_mul_le_mul_right_c (2 * mu11) (2 * D) (y * y) (nat_mul_le_mul_left_c 2 mu11 D h11)
  have h2y_sq : (2 * y) * (2 * y) = 2 * (y * y) + 2 * (y * y) := by
    calc (2 * y) * (2 * y)
        = (2 * y) * 2 * y := (nat_mul_assoc_c (2 * y) 2 y).symm
      _ = (2 * (y * 2)) * y := by rw [nat_mul_assoc_c 2 y 2]
      _ = (2 * (2 * y)) * y := by rw [Nat.mul_comm y 2]
      _ = ((2 * 2) * y) * y := by rw [nat_mul_assoc_c 2 2 y]
      _ = (2 + 2) * (y * y) := by rw [nat_mul_assoc_c (2 * 2) y y]
      _ = 2 * (y * y) + 2 * (y * y) := nat_add_mul_c 2 2 (y * y)
  have hB_eq : D * ((2 * y) * (2 * y)) = D * (2 * (y * y)) + 2 * D * (y * y) := by
    rw [h2y_sq, Nat.mul_add]
    have t : D * (2 * (y * y)) = 2 * D * (y * y) := by
      rw [← nat_mul_assoc_c D 2 (y * y), Nat.mul_comm D 2]
    rw [← t]
  have hxy_comm : 2 * y * x = 2 * (x * y) := by rw [nat_mul_assoc_c 2 y x, Nat.mul_comm y x]
  have hxy_comm2 : x * (2 * y) = 2 * (x * y) := by
    rw [← nat_mul_assoc_c x 2 y, Nat.mul_comm x 2, nat_mul_assoc_c 2 x y]
  have hA_sq : (x + 2 * y) * (x + 2 * y) = (x * x + 2 * (y * y)) + 4 * (x * y) + 2 * (y * y) := by
    calc (x + 2 * y) * (x + 2 * y)
        = x * (x + 2 * y) + (2 * y) * (x + 2 * y) := nat_add_mul_c x (2 * y) (x + 2 * y)
      _ = (x * x + x * (2 * y)) + ((2 * y) * x + (2 * y) * (2 * y)) := by
            rw [Nat.mul_add x x (2 * y), Nat.mul_add (2 * y) x (2 * y)]
      _ = (x * x + 2 * (x * y)) + (2 * (x * y) + (2 * (y * y) + 2 * (y * y))) := by
            rw [hxy_comm, hxy_comm2, h2y_sq]
      _ = x * x + (2 * (x * y) + (2 * (x * y) + (2 * (y * y) + 2 * (y * y)))) :=
            Nat.add_assoc (x * x) (2 * (x * y)) _
      _ = x * x + ((2 * (x * y) + 2 * (x * y)) + (2 * (y * y) + 2 * (y * y))) := by
            rw [← Nat.add_assoc (2 * (x * y)) (2 * (x * y)) _]
      _ = x * x + (4 * (x * y) + (2 * (y * y) + 2 * (y * y))) := by
            rw [← nat_add_mul_c 2 2 (x * y)]
      _ = x * x + ((4 * (x * y) + 2 * (y * y)) + 2 * (y * y)) := by
            rw [← Nat.add_assoc (4 * (x * y)) (2 * (y * y)) (2 * (y * y))]
      _ = x * x + ((2 * (y * y) + 4 * (x * y)) + 2 * (y * y)) := by
            rw [Nat.add_comm (4 * (x * y)) (2 * (y * y))]
      _ = (x * x + (2 * (y * y) + 4 * (x * y))) + 2 * (y * y) :=
            (Nat.add_assoc (x * x) (2 * (y * y) + 4 * (x * y)) (2 * (y * y))).symm
      _ = (x * x + 2 * (y * y)) + 4 * (x * y) + 2 * (y * y) := by
            rw [← Nat.add_assoc (x * x) (2 * (y * y)) (4 * (x * y))]
  have hA_eq : D * ((x + 2 * y) * (x + 2 * y)) =
      D * (x * x + 2 * (y * y)) + 4 * D * (x * y) + 2 * D * (y * y) := by
    rw [hA_sq, Nat.mul_add, Nat.mul_add]
    have t4 : D * (4 * (x * y)) = 4 * D * (x * y) := by
      rw [← nat_mul_assoc_c D 4 (x * y), Nat.mul_comm D 4]
    have t2 : D * (2 * (y * y)) = 2 * D * (y * y) := by
      rw [← nat_mul_assoc_c D 2 (y * y), Nat.mul_comm D 2]
    rw [t4, t2]
  have hC_sq : (x + y) * (x + y) = (x * x + y * y) + 2 * (x * y) := by
    calc (x + y) * (x + y)
        = x * (x + y) + y * (x + y) := nat_add_mul_c x y (x + y)
      _ = (x * x + x * y) + (y * x + y * y) := by rw [Nat.mul_add, Nat.mul_add]
      _ = (x * x + x * y) + (x * y + y * y) := by rw [Nat.mul_comm y x]
      _ = x * x + (x * y + (x * y + y * y)) := Nat.add_assoc (x * x) (x * y) _
      _ = x * x + ((x * y + x * y) + y * y) := by rw [← Nat.add_assoc (x * y) (x * y) (y * y)]
      _ = x * x + (2 * (x * y) + y * y) := by
            rw [show x * y + x * y = (1 + 1) * (x * y) from by rw [nat_add_mul_c, Nat.one_mul]]
      _ = x * x + (y * y + 2 * (x * y)) := by rw [Nat.add_comm (2 * (x * y)) (y * y)]
      _ = (x * x + y * y) + 2 * (x * y) := (Nat.add_assoc (x * x) (y * y) (2 * (x * y))).symm
  have hC_eq : D * ((x + y) * (x + y)) = D * (x * x + y * y) + 2 * D * (x * y) := by
    rw [hC_sq, Nat.mul_add]
    have t2 : D * (2 * (x * y)) = 2 * D * (x * y) := by
      rw [← nat_mul_assoc_c D 2 (x * y), Nat.mul_comm D 2]
    rw [t2]
  have pA : D * (x * x + 2 * (y * y)) + 4 * mu1 * (x * y) + 2 * mu11 * (y * y) ≤
      D * (x * x + 2 * (y * y)) + 4 * D * (x * y) + 2 * D * (y * y) :=
    nat_add_le_add_c _ _ _ _ (nat_add_le_add_left_c (D * (x * x + 2 * (y * y))) _ _ hxy4) hyy2
  have pB : D * (2 * (y * y)) + 2 * mu11 * (y * y) ≤ D * (2 * (y * y)) + 2 * D * (y * y) :=
    nat_add_le_add_left_c (D * (2 * (y * y))) _ _ hyy2
  have pC : D * (x * x + y * y) + 2 * mu1 * (x * y) ≤ D * (x * x + y * y) + 2 * D * (x * y) :=
    nat_add_le_add_left_c (D * (x * x + y * y)) _ _ hxy2
  exact ⟨hA_eq.symm ▸ pA, hB_eq.symm ▸ pB, hC_eq.symm ▸ pC⟩
