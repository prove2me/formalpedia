-- Prove2me | solution 1 for StrassenSpectrumObstruction.bgood_failure_factorization_and_rootfree
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:46:30.590075+00:00
-- url     : https://prove2.me/submissions/0f97a0b1-e179-45a0-be87-b81a4e3ab92a

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution (r p q : Nat)
    (hr : 1 ≤ r) (hp : 0 < p) (hpq : p < q) :
    (∀ x y : Int, (x * y + 1) - (x + y) = (x - 1) * (y - 1)) ∧
    1 < (2 * r) ^ p ∧ 1 < (2 * r) ^ (q - p) := by
  have hpow : ∀ (d e : Nat), 2 ≤ d → 1 ≤ e → 1 < d ^ e := by
    intro d e hd he
    cases e with
    | zero => omega
    | succ k =>
        have hpos : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
        simp only [Nat.pow_succ]
        have := Nat.mul_le_mul hpos hd
        omega
  refine ⟨fun x y => ?_, hpow (2 * r) p (by omega) hp, hpow (2 * r) (q - p) (by omega) (by omega)⟩
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega
