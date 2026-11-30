-- Prove2me | solution 1 for Erdos274.PrimeOrder.piBelow_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:45.590929+00:00
-- url     : https://prove2.me/submissions/5a605d12-c6b9-4d0c-b87a-3ba6e54836b4

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_97.hex_9b.Thm_Erdos274_PrimeOrder_primesBelow_mono
public import Theorems.hex_73.hex_a7.Thm_Erdos274_mertensProd_le_of_subset


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution {m n : ℕ} (h : m ≤ n) : piBelow m ≤ piBelow n :=
  mertensProd_le_of_subset (fun _ hq ↦ Nat.prime_of_mem_primesBelow hq)
    (primesBelow_mono h)
end Erdos274.PrimeOrder
