-- Prove2me | solution 1 for LinearSetReconciliation327.Main.rowLen_eq_ceil
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:53:46.64305+00:00
-- url     : https://prove2.me/submissions/ac0d4961-2146-43da-8430-0cd184156671

import Mathlib
import Definitions.hex_2a.hex_e9.Def_LinearSetReconciliation327_Main_Basic

open Finset

theorem solution (n d j : ℕ) (hj : j < d) :
    LinearSetReconciliation327.Main.rowLen n d j = (n + d - 1 - j) / d ∧
      (∀ v, v < LinearSetReconciliation327.Main.rowLen n d j ↔ v * d + j < n) := by
  have hd : 0 < d := by omega
  have key : (range n).filter (fun p => p % d = j) =
      (range ((n + d - 1 - j) / d)).image (fun v => v * d + j) := by
    ext p
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hp, hpj⟩
      have h1 := Nat.div_add_mod' p d
      refine ⟨p / d, ?_, by omega⟩
      apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.succ_mul]; omega
    · rintro ⟨v, hv, rfl⟩
      have h2 := (Nat.le_div_iff_mul_le hd).mp hv
      rw [Nat.succ_mul] at h2
      refine ⟨by omega, ?_⟩
      rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hj
  have hlen : LinearSetReconciliation327.Main.rowLen n d j = (n + d - 1 - j) / d := by
    unfold LinearSetReconciliation327.Main.rowLen
    rw [key, card_image_of_injective _ (fun a b h => by
      have h' : a * d + j = b * d + j := h
      exact Nat.eq_of_mul_eq_mul_right hd (by omega)), card_range]
  refine ⟨hlen, fun v => ?_⟩
  rw [hlen]
  constructor
  · intro hv
    have h2 := (Nat.le_div_iff_mul_le hd).mp hv
    rw [Nat.succ_mul] at h2
    omega
  · intro hv
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.succ_mul]; omega
