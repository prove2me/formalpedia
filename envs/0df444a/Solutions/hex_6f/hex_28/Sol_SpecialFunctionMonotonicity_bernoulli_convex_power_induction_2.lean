-- Prove2me | solution 2 for SpecialFunctionMonotonicity.bernoulli_convex_power_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:00:56.598079+00:00
-- url     : https://prove2.me/submissions/1f3d7198-c6f2-4d07-873a-429dcf113e00

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (r : Int) (hr : 0 ≤ r) :
    ∀ k : Nat, 1 + (k : Int) * r ≤ (1 + r) ^ k ∧
      (0 < r → 2 ≤ k → 1 + (k : Int) * r < (1 + r) ^ k)
  | 0 => ⟨by simp, fun _ hk => by omega⟩
  | 1 => ⟨by grind, fun _ hk => by omega⟩
  | k + 2 => by
    have ih := solution r hr (k + 1)
    have hmul : (1 + ((k + 1 : Nat) : Int) * r) * (1 + r) ≤ (1 + r) ^ (k + 1) * (1 + r) :=
      Int.mul_le_mul_of_nonneg_right ih.1 (by omega)
    have hpow : (1 + r) ^ (k + 2) = (1 + r) ^ (k + 1) * (1 + r) := by grind
    have hexp :
        (1 + ((k + 1 : Nat) : Int) * r) * (1 + r)
          = 1 + ((k + 2 : Nat) : Int) * r + ((k + 1 : Nat) : Int) * (r * r) := by
      push_cast; grind
    have hrr : 0 ≤ ((k + 1 : Nat) : Int) * (r * r) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg hr hr)
    refine ⟨by omega, ?_⟩
    intro hrpos _
    have hrr_pos : 0 < ((k + 1 : Nat) : Int) * (r * r) :=
      Int.mul_pos (by omega) (Int.mul_pos hrpos hrpos)
    omega
