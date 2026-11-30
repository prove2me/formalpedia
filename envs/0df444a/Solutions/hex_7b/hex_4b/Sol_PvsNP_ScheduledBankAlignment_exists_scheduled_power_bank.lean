-- Prove2me | solution 1 for PvsNP.ScheduledBankAlignment.exists_scheduled_power_bank
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T07:26:31.84761+00:00
-- url     : https://prove2.me/submissions/1937f8fd-9999-433f-9a7d-3f5b330d99c6

import Mathlib

set_option autoImplicit false

namespace PowerBankAlignmentProof

/-- Length from a power-of-two address through the next scheduled batch
boundary. If the address is aligned, a whole batch remains. -/
def room (batch exponent : ℕ) : ℕ :=
  batch - (2 ^ exponent) % batch

private theorem room_doubles_below {batch bank exponent : ℕ}
    (half : 2 * bank ≤ batch) (bad : room batch exponent < bank) :
    room batch (exponent + 1) = 2 * room batch exponent := by
  have batchPos : 0 < batch := by omega
  let addr : ℕ := 2 ^ exponent
  let rest : ℕ := addr % batch
  have restLt : rest < batch := Nat.mod_lt _ batchPos
  have bad' : batch - rest < bank := bad
  have twiceGe : batch ≤ 2 * rest := by omega
  have tailLt : 2 * rest - batch < batch := by omega
  have residue : (2 ^ (exponent + 1)) % batch = 2 * rest - batch := by
    calc
      (2 ^ (exponent + 1)) % batch = (addr + addr) % batch := by
        rw [pow_succ]
        congr 1
        dsimp [addr]
        omega
      _ = (rest + rest) % batch := Nat.add_mod addr addr batch
      _ = (2 * rest - batch + batch) % batch := by
        congr 1
        omega
      _ = 2 * rest - batch := by simp [Nat.mod_eq_of_lt tailLt]
  change batch - (2 ^ (exponent + 1)) % batch = 2 * (batch - rest)
  rw [residue]
  omega

/-- A power-of-two bank fits in one scheduled batch at some exponent in
an interval whose length is the base-two logarithm of the bank length. -/
theorem exists_room_for_power_bank (batch bankExp start : ℕ)
    (half : 2 * 2 ^ bankExp ≤ batch) :
    ∃ exponent, start ≤ exponent ∧ exponent ≤ start + bankExp ∧
      2 ^ bankExp ≤ room batch exponent := by
  have powerPos : 0 < (2 : ℕ) ^ bankExp := by positivity
  have batchPos : 0 < batch := by omega
  by_contra! missing
  have grows (delta : ℕ) (inBand : delta ≤ bankExp) :
      2 ^ delta ≤ room batch (start + delta) := by
    induction delta with
    | zero =>
      have restLt := Nat.mod_lt (2 ^ start) batchPos
      change 1 ≤ batch - (2 ^ (start + 0)) % batch
      rw [Nat.add_zero]
      omega
    | succ delta ih =>
      have smaller : delta ≤ bankExp := by omega
      have bad := missing (start + delta) (by omega) (by omega)
      change 2 ^ (delta + 1) ≤ room batch (start + delta + 1)
      rw [room_doubles_below half bad, pow_succ]
      have bound := ih smaller
      omega
  exact (Nat.not_lt_of_ge (grows bankExp le_rfl)) (missing (start + bankExp) (by omega) le_rfl)

/-- A bank of length `2^bankExp` beginning at a power-of-two address is
fully inside the batch whose start is obtained by flooring that address. -/
theorem exists_scheduled_power_bank (batch bankExp start : ℕ)
    (half : 2 * 2 ^ bankExp ≤ batch) :
    ∃ exponent, start ≤ exponent ∧ exponent ≤ start + bankExp ∧
      (2 ^ exponent / batch) * batch ≤ 2 ^ exponent ∧
      2 ^ exponent + 2 ^ bankExp ≤ (2 ^ exponent / batch) * batch + batch := by
  obtain ⟨exponent, lower, upper, fits⟩ := exists_room_for_power_bank batch bankExp start half
  have decomp : (2 ^ exponent / batch) * batch + (2 ^ exponent) % batch = 2 ^ exponent := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  change 2 ^ bankExp ≤ batch - (2 ^ exponent) % batch at fits
  have bankPos : 0 < (2 : ℕ) ^ bankExp := by positivity
  exact ⟨exponent, lower, upper, by omega, by omega⟩

end PowerBankAlignmentProof

theorem solution (batch bankExp start : ℕ)
    (half : 2 * 2 ^ bankExp ≤ batch) :
    ∃ exponent, start ≤ exponent ∧ exponent ≤ start + bankExp ∧
      (2 ^ exponent / batch) * batch ≤ 2 ^ exponent ∧
      2 ^ exponent + 2 ^ bankExp ≤ (2 ^ exponent / batch) * batch + batch := by
  exact PowerBankAlignmentProof.exists_scheduled_power_bank batch bankExp start half
