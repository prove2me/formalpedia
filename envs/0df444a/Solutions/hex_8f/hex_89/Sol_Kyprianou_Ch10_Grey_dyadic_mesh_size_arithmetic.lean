-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.dyadic_mesh_size_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:22:11.171887+00:00
-- url     : https://prove2.me/submissions/79cc2450-2906-4358-9446-f9d5e21a23ce

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Algebra.Order.Archimedean

set_option autoImplicit false
open Filter
open scoped NNReal Topology
open Kyprianou.Ch10

theorem solution (H : ℕ) (hH : 0 < H) :
    let h := fun m : ℕ => ((2 : Time)^m)⁻¹
    let n := fun m : ℕ => H*2^m-1
    (Tendsto h atTop (nhds 0)) ∧
      (∀ m, 0 < h m ∧ h m ≤ 1 ∧ n m+1 = H*2^m ∧
        ((n m+1 : ℕ) : Time) * h m = (H : Time)) := by
  let h := fun m : ℕ => ((2 : Time)^m)⁻¹
  let n := fun m : ℕ => H*2^m-1
  refine ⟨?_,?_⟩
  · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : Time) ≤ (2 : Time)⁻¹ from zero_le)
      (show (2 : Time)⁻¹ < 1 by norm_num)
    simpa only [h,inv_pow] using ht
  · intro m
    have h2 : (0 : Time) < (2 : Time)^m := pow_pos (by norm_num) _
    have HH : 0 < H*2^m := Nat.mul_pos hH (Nat.pow_pos (by decide))
    have hN : n m+1 = H*2^m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr HH.ne')
    refine ⟨inv_pos.mpr h2, ?_, hN, ?_⟩
    · exact (inv_le_one₀ h2).mpr (one_le_pow₀ (by norm_num))
    · rw [hN, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      change (H : Time) * (2 : Time)^m * ((2 : Time)^m)⁻¹ = _
      rw [mul_assoc,mul_inv_cancel₀ h2.ne',mul_one]
