-- Prove2me | solution 1 for UnionClosedWojcik.mobius_chord_min
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:11:33.69118+00:00
-- url     : https://prove2.me/submissions/2c079210-28d2-4d9c-b02a-b8311f26e68e

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik in
theorem solution (m0 D k L0 L1 L c_num c_den : Nat)
    (hD : 1 ≤ D) (hk : k ≤ D) (hL01 : L0 ≤ L1)
    (hchord : D * L0 + k * (L1 - L0) ≤ D * L)
    (he0 : c_num * (m0 + 1) ≤ c_den * L0)
    (he1 : c_num * (m0 + D + 1) ≤ c_den * L1) :
    c_num * (m0 + k + 1) ≤ c_den * L := by
  have h1 : (D - k) * (c_num * (m0 + 1)) ≤ (D - k) * (c_den * L0) :=
    Nat.mul_le_mul_left (D - k) he0
  have h2 : k * (c_num * (m0 + D + 1)) ≤ k * (c_den * L1) :=
    Nat.mul_le_mul_left k he1
  have hsum := Nat.add_le_add h1 h2
  have hlhs : (D - k) * (c_num * (m0 + 1)) + k * (c_num * (m0 + D + 1)) =
      D * (c_num * (m0 + k + 1)) := by
    have ha : (D - k) * (m0 + 1) + k * (m0 + D + 1) = D * (m0 + k + 1) := by
      have hdk : (D - k) + k = D := Nat.sub_add_cancel hk
      have e1 : k * (m0 + D + 1) = k * (m0 + 1) + k * D := by
        rw [show m0 + D + 1 = (m0 + 1) + D by omega, Nat.mul_add]
      have e2 : (D - k) * (m0 + 1) + k * (m0 + 1) = D * (m0 + 1) := by
        rw [← Nat.add_mul, hdk]
      have e3 : D * (m0 + k + 1) = D * (m0 + 1) + D * k := by
        rw [show m0 + k + 1 = (m0 + 1) + k by omega, Nat.mul_add]
      have e4 : k * D = D * k := Nat.mul_comm k D
      omega
    calc (D - k) * (c_num * (m0 + 1)) + k * (c_num * (m0 + D + 1))
        = c_num * ((D - k) * (m0 + 1)) + c_num * (k * (m0 + D + 1)) := by
            rw [Nat.mul_left_comm (D - k) c_num, Nat.mul_left_comm k c_num]
      _ = c_num * ((D - k) * (m0 + 1) + k * (m0 + D + 1)) := by rw [← Nat.mul_add]
      _ = c_num * (D * (m0 + k + 1)) := by rw [ha]
      _ = D * (c_num * (m0 + k + 1)) := by rw [Nat.mul_left_comm]
  have hrhs_eq : (D - k) * L0 + k * L1 = D * L0 + k * (L1 - L0) := by
    have hL1 : L1 = L0 + (L1 - L0) := (Nat.add_sub_cancel' hL01).symm
    have hdk : (D - k) + k = D := Nat.sub_add_cancel hk
    calc (D - k) * L0 + k * L1
        = (D - k) * L0 + k * (L0 + (L1 - L0)) := by rw [← hL1]
      _ = (D - k) * L0 + k * L0 + k * (L1 - L0) := by rw [Nat.mul_add, Nat.add_assoc]
      _ = D * L0 + k * (L1 - L0) := by rw [← Nat.add_mul, hdk]
  have hrhs : (D - k) * (c_den * L0) + k * (c_den * L1) ≤ D * (c_den * L) := by
    calc (D - k) * (c_den * L0) + k * (c_den * L1)
        = c_den * ((D - k) * L0) + c_den * (k * L1) := by
            rw [Nat.mul_left_comm (D - k) c_den, Nat.mul_left_comm k c_den]
      _ = c_den * ((D - k) * L0 + k * L1) := by rw [← Nat.mul_add]
      _ = c_den * (D * L0 + k * (L1 - L0)) := by rw [hrhs_eq]
      _ ≤ c_den * (D * L) := Nat.mul_le_mul_left c_den hchord
      _ = D * (c_den * L) := by rw [Nat.mul_left_comm]
  rw [hlhs] at hsum
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans hsum hrhs) hD
