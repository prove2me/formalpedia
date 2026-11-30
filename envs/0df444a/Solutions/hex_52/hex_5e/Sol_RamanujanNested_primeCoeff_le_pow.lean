-- Prove2me | solution 1 for RamanujanNested.primeCoeff_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:58:49.195174+00:00
-- url     : https://prove2.me/submissions/f7c6dc17-9167-4360-8386-4ad33bbe31b6

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.PrimeCounting
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain
public import Theorems.hex_fc.hex_78.Thm_RamanujanNested_nth_prime_le_four_pow

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution (k : ℕ) : primeCoeff k ≤ (4 : ℝ) ^ k := by
  unfold primeCoeff
  split
  · positivity
  · rename_i hk
    have hbound : Nat.nth Nat.Prime (k - 1) ≤ 4 ^ ((k - 1) + 1) := nth_prime_le_four_pow (k - 1)
    have hk1 : (k - 1) + 1 = k := by omega
    rw [hk1] at hbound
    exact_mod_cast hbound
end RamanujanNested
