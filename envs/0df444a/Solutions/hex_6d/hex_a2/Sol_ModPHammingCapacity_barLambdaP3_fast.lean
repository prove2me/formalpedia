-- Prove2me | solution 1 for ModPHammingCapacity.barLambdaP3_fast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:29:54.907728+00:00
-- url     : https://prove2.me/submissions/911547c6-8c7d-4977-acbe-3172cc3f0ec1

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution (n k : Nat) :
    barLambdaP3 n k =
    -((-27 : Int) ^ (k / 6) *
      zwTrace (zwMul (zwPow (1, 1) ((n - k) % 6)) (zwPow (1, -1) (k % 6)))) / 3 := by
  have step : ∀ k : Nat, zwPow (1, -1) (k + 6) =
      ((-27 : Int) * (zwPow (1, -1) k).1, (-27 : Int) * (zwPow (1, -1) k).2) := by
    intro k
    simp only [zwPow, zwMul]
    generalize zwPow (1, -1) k = z
    obtain ⟨a, b⟩ := z
    ext <;> simp <;> ring
  have mod6 : ∀ q r : Nat, zwPow (1, -1) (6 * q + r) =
      ((-27 : Int) ^ q * (zwPow (1, -1) r).1, (-27 : Int) ^ q * (zwPow (1, -1) r).2) := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have : 6 * (q + 1) + r = (6 * q + r) + 6 := by omega
      rw [this, step, ih]
      ext <;> simp [pow_succ] <;> ring
  have pstep : ∀ k : Nat, zwPow (1, 1) (k + 6) = zwPow (1, 1) k := by
    intro k
    simp only [zwPow, zwMul]
    generalize zwPow (1, 1) k = z
    obtain ⟨a, b⟩ := z
    ext <;> simp <;> ring
  have pmod : ∀ q r : Nat, zwPow (1, 1) (6 * q + r) = zwPow (1, 1) r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have : 6 * (q + 1) + r = (6 * q + r) + 6 := by omega
      rw [this, pstep, ih]
  have h1 : zwPow (1, 1) (n - k) = zwPow (1, 1) ((n - k) % 6) := by
    conv_lhs => rw [← Nat.div_add_mod (n - k) 6]
    exact pmod _ _
  have h2 : zwPow (1, -1) k = ((-27 : Int) ^ (k / 6) * (zwPow (1, -1) (k % 6)).1,
      (-27 : Int) ^ (k / 6) * (zwPow (1, -1) (k % 6)).2) := by
    conv_lhs => rw [← Nat.div_add_mod k 6]
    exact mod6 _ _
  unfold barLambdaP3
  rw [h1, h2]
  obtain ⟨a, b⟩ := zwPow (1, 1) ((n - k) % 6)
  obtain ⟨c, d⟩ := zwPow (1, -1) (k % 6)
  simp only [zwMul, zwTrace]
  congr 2
  ring
