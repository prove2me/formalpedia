-- Prove2me | solution 2 for CriticalSparseQ2.lemma_2_4_rank2_kernel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:08:04.191682+00:00
-- url     : https://prove2.me/submissions/fe039f91-71a6-4ba2-94b9-fb2070facf8c

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution (g1 g2 g3 w1 w2 w3 r1 r2 r3 γ1 γ2 γ3 : Int)
    (h1 : g1 + w1 * w1 = r1 * r1)
    (h2 : g2 + w2 * w2 = r2 * r2)
    (h3 : g3 + w3 * w3 = r3 * r3)
    (hker : w1 * γ1 + w2 * γ2 + w3 * γ3 = 0) :
    g1 * γ1 + (-(w1 * w2)) * γ2 + (-(w1 * w3)) * γ3 = r1 * r1 * γ1 ∧
    (-(w2 * w1)) * γ1 + g2 * γ2 + (-(w2 * w3)) * γ3 = r2 * r2 * γ2 ∧
    (-(w3 * w1)) * γ1 + (-(w3 * w2)) * γ2 + g3 * γ3 = r3 * r3 * γ3 := by
  have hg1 : g1 = r1 * r1 - w1 * w1 := by omega
  have hg2 : g2 = r2 * r2 - w2 * w2 := by omega
  have hg3 : g3 = r3 * r3 - w3 * w3 := by omega
  have eq1 : g1 * γ1 + (-(w1 * w2)) * γ2 + (-(w1 * w3)) * γ3 = r1 * r1 * γ1 := by
    have hmul : w1 * (w1 * γ1 + w2 * γ2 + w3 * γ3) = 0 := by rw [hker, Int.mul_zero]
    rw [hg1, Int.sub_mul, Int.neg_mul, Int.neg_mul]
    have a1 : w1 * w1 * γ1 + w1 * w2 * γ2 + w1 * w3 * γ3 = 0 := by
      have expand : w1 * (w1 * γ1 + w2 * γ2 + w3 * γ3) =
          w1 * (w1 * γ1) + w1 * (w2 * γ2) + w1 * (w3 * γ3) := by
        rw [Int.mul_add, Int.mul_add]
      rw [expand, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc] at hmul
      exact hmul
    omega
  have eq2 : (-(w2 * w1)) * γ1 + g2 * γ2 + (-(w2 * w3)) * γ3 = r2 * r2 * γ2 := by
    have hmul : w2 * (w1 * γ1 + w2 * γ2 + w3 * γ3) = 0 := by rw [hker, Int.mul_zero]
    rw [hg2, Int.sub_mul, Int.neg_mul, Int.neg_mul]
    have a2 : w2 * w1 * γ1 + w2 * w2 * γ2 + w2 * w3 * γ3 = 0 := by
      have expand : w2 * (w1 * γ1 + w2 * γ2 + w3 * γ3) =
          w2 * (w1 * γ1) + w2 * (w2 * γ2) + w2 * (w3 * γ3) := by
        rw [Int.mul_add, Int.mul_add]
      rw [expand, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc] at hmul
      exact hmul
    omega
  have eq3 : (-(w3 * w1)) * γ1 + (-(w3 * w2)) * γ2 + g3 * γ3 = r3 * r3 * γ3 := by
    have hmul : w3 * (w1 * γ1 + w2 * γ2 + w3 * γ3) = 0 := by rw [hker, Int.mul_zero]
    rw [hg3, Int.sub_mul, Int.neg_mul, Int.neg_mul]
    have a3 : w3 * w1 * γ1 + w3 * w2 * γ2 + w3 * w3 * γ3 = 0 := by
      have expand : w3 * (w1 * γ1 + w2 * γ2 + w3 * γ3) =
          w3 * (w1 * γ1) + w3 * (w2 * γ2) + w3 * (w3 * γ3) := by
        rw [Int.mul_add, Int.mul_add]
      rw [expand, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc] at hmul
      exact hmul
    omega
  exact ⟨eq1, eq2, eq3⟩
