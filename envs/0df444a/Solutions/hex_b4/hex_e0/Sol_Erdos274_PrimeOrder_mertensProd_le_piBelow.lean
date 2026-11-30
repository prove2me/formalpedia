-- Prove2me | solution 1 for Erdos274.PrimeOrder.mertensProd_le_piBelow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:55.675043+00:00
-- url     : https://prove2.me/submissions/3e76d2e8-9123-4117-a84d-1027d10e67a6

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_73.hex_a7.Thm_Erdos274_mertensProd_le_of_subset


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution {p : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (hlt : ∀ q ∈ Q, q < p) : mertensProd Q ≤ piBelow p :=
  mertensProd_le_of_subset (fun _ hq ↦ Nat.prime_of_mem_primesBelow hq)
    (fun q hq ↦ Nat.mem_primesBelow.mpr ⟨hlt q hq, hQ q hq⟩)
end Erdos274.PrimeOrder
