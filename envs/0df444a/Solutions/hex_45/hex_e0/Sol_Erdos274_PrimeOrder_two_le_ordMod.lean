-- Prove2me | solution 1 for Erdos274.PrimeOrder.two_le_ordMod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:56.632331+00:00
-- url     : https://prove2.me/submissions/68774b18-073f-48fc-ac7e-c6d291212611

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_e6.hex_57.Thm_Erdos274_PrimeOrder_ordMod_pos_of_mem
public import Theorems.hex_19.hex_fd.Thm_Erdos274_PrimeOrder_lt_pow_ordMod

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    2 ≤ ordMod p q := by
  have h := lt_pow_ordMod hp hq hqp
  have hpos : 0 < ordMod p q :=
    ordMod_pos_of_mem hp (Nat.mem_primesBelow.mpr ⟨hqp, hq⟩)
  by_contra hlt
  have h1 : ordMod p q = 1 := by omega
  rw [h1, pow_one] at h
  omega
end Erdos274.PrimeOrder
