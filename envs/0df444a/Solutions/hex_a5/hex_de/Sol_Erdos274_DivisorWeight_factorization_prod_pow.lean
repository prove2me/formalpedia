-- Prove2me | solution 1 for Erdos274.DivisorWeight.factorization_prod_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:08:20.353793+00:00
-- url     : https://prove2.me/submissions/08879caf-73ab-4826-bb55-06f4f6c03ea5

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}
variable [Fintype ι]
variable (hq : ∀ i, (q i).Prime)
include hq
namespace Erdos274.DivisorWeight
theorem _root_.solution (a : ι → ℕ) :
    (∏ i, q i ^ a i).factorization = ∑ i, Finsupp.single (q i) (a i) := by
  rw [Nat.factorization_prod fun i _ ↦ pow_ne_zero _ (hq i).ne_zero]
  exact Finset.sum_congr rfl fun i _ ↦ (hq i).factorization_pow
end Erdos274.DivisorWeight
