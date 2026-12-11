-- Prove2me | solution 1 for SpecialFunctionMonotonicity.gautschi_sinh_power_coeff_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:00:10.762944+00:00
-- url     : https://prove2.me/submissions/1b3f3965-15b5-4600-80cc-65afce5af2ba

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Theorems.hex_ba.hex_f1.Thm_SpecialFunctionMonotonicity_pow_lt_pow_nat

open SpecialFunctionMonotonicity

theorem solution (q d : Nat) (hq : 0 < q) (hqt : q < d) :
    ∀ k : Nat, 1 ≤ k → q ^ (2 * k) < d ^ (2 * k) ∧ 0 < q * (d ^ (2 * k) - q ^ (2 * k)) := by
  intro k hk
  have hlt : q ^ (2 * k) < d ^ (2 * k) := pow_lt_pow_nat q d hqt (2 * k) (by omega)
  exact ⟨hlt, Nat.mul_pos hq (by omega)⟩
