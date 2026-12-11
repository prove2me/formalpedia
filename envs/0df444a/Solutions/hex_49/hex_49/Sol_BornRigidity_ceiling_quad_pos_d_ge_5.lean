-- Prove2me | solution 1 for BornRigidity.ceiling_quad_pos_d_ge_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:34:47.146232+00:00
-- url     : https://prove2.me/submissions/b761c0b8-36c0-4e85-a0d6-8e9a21e2697a

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem solution (m : Nat) :
    let d : Int := (m : Int) + 5
    d * d - 2 * d - 6 = (m : Int)^2 + 8 * (m : Int) + 9 ∧
    d * d - 2 * d - 6 > 0 := by
  dsimp only
  let x : Int := (m : Int)
  change (x + 5) * (x + 5) - 2 * (x + 5) - 6 = x^2 + 8 * x + 9 ∧ (x + 5) * (x + 5) - 2 * (x + 5) - 6 > 0
  have hpow2 : x^2 = x * x := by simp [Int.pow_succ]
  have h5x : x * 5 = 5 * x := Int.mul_comm x 5
  have hid : (x + 5) * (x + 5) - 2 * (x + 5) - 6 = x^2 + 8 * x + 9 := by
    rw [hpow2]
    simp only [Int.add_mul, Int.mul_add]
    rw [h5x]
    omega
  refine ⟨hid, ?_⟩
  rw [hid, hpow2]
  have hx : (0 : Int) <= x := Int.natCast_nonneg m
  have hx2 : (0 : Int) <= x * x := Int.mul_nonneg hx hx
  omega
