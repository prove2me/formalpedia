-- Prove2me | solution 2 for CoolingCodesOptimalBounds.T07_family_A_edge_budget_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:45:07.399482+00:00
-- url     : https://prove2.me/submissions/c4bc43bd-1258-48bb-9352-8c0f79e126db

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w ell : Nat) (hw : 4 ≤ w) :
    ell * ((2 * w - 4) * (2 * w - 5)) = 2 * ((2 * w - 3) * (ell * (w - 3)) + ell) := by
  have h1 : (2 * w - 4) * (2 * w - 5) = 2 * ((2 * w - 3) * (w - 3) + 1) := by
    have ha : 2 * w - 4 = 2 * (w - 2) := by omega
    rw [ha, Nat.mul_assoc]
    congr 1
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 4 := ⟨w - 4, by omega⟩
    have s1 : k + 4 - 2 = k + 2 := by omega
    have s2 : 2 * (k + 4) - 5 = 2 * k + 3 := by omega
    have s3 : 2 * (k + 4) - 3 = 2 * k + 5 := by omega
    have s4 : k + 4 - 3 = k + 1 := by omega
    rw [s1, s2, s3, s4]
    have hc : k * (2 * k) = 2 * (k * k) := by
      rw [Nat.mul_comm k (2 * k), Nat.mul_assoc]
    have hc2 : 2 * k * k = 2 * (k * k) := Nat.mul_assoc 2 k k
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  rw [h1]
  have h2 : ell * (2 * ((2 * w - 3) * (w - 3) + 1)) = 2 * (ell * ((2 * w - 3) * (w - 3)) + ell) := by
    rw [← Nat.mul_assoc, Nat.mul_comm ell 2, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
  rw [h2]
  have h3 : ell * ((2 * w - 3) * (w - 3)) = (2 * w - 3) * (ell * (w - 3)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm ell (2 * w - 3), Nat.mul_assoc]
  rw [h3]
