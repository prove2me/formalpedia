-- Prove2me | solution 1 for BealCycle19.hasse_weil_and_wave14a_ledger
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:28:55.419936+00:00
-- url     : https://prove2.me/submissions/2c9aec62-ec73-4468-b77a-2bbe0fcd505b

theorem solution :
    (∀ p : Nat, 79 ≤ p → (p - 5) ^ 2 > 64 * p) ∧
    (∀ p : Nat, 431 ≤ p → (p - 11) ^ 2 > 400 * p) ∧
    11852785185 + 13007173657 + 1927696694 = 26787655536 ∧
    9215680557101 + 26787655536 = 9242468212637 ∧
    21 ^ 29 < 2 ^ 128 ∧
    920 ^ 13 < 2 ^ 128 ∧
    180 ^ 17 < 2 ^ 128 := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · intro p hp
    have hk : p - 5 = (p - 79) + 74 := by omega
    rw [hk, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hnn : 0 ≤ (p - 79) * (p - 79) := Nat.zero_le _
    omega
  · intro p hp
    have hk : p - 11 = (p - 431) + 420 := by omega
    rw [hk, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hnn : 0 ≤ (p - 431) * (p - 431) := Nat.zero_le _
    omega
