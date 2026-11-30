-- Prove2me | solution 1 for Erdos274.PrimeOrder.three_le_ordMod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:36.512419+00:00
-- url     : https://prove2.me/submissions/13a90380-069c-45d5-ad6f-ec4170a41390

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_45.hex_e0.Thm_Erdos274_PrimeOrder_two_le_ordMod

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution {p q : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hq : q.Prime) (hqp : q < p) :
    3 ≤ ordMod p q := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := two_le_ordMod hp hq hqp
  by_contra hlt
  have hord : ordMod p q = 2 := by omega
  have h1 : ((q : ℕ) : ZMod p) ^ 2 = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
  have h3 : ((q - 1 : ℕ) : ZMod p) * ((q + 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub hq.one_lt.le]
    push_cast
    linear_combination h1
  rcases mul_eq_zero.mp h3 with h | h
  · have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
    have := Nat.le_of_dvd (by have := hq.two_le; omega) hd
    omega
  · have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
    have hle := Nat.le_of_dvd (by omega) hd
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    have hq2 : q = 2 := hq.even_iff.mp ⟨k, by omega⟩
    omega
end Erdos274.PrimeOrder
