-- Prove2me | solution 1 for Erdos274.DivisorWeight.vec_prod_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:27.575821+00:00
-- url     : https://prove2.me/submissions/357408dd-c2ed-4b27-930a-066b905788e1

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_b2.hex_1d.Thm_Erdos274_DivisorWeight_factorization_prod_pow_apply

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
variable (hqi : Function.Injective q)
include hqi
namespace Erdos274.DivisorWeight
theorem _root_.solution (a : ι → ℕ) : vec q (∏ i, q i ^ a i) = a :=
  funext (factorization_prod_pow_apply hq hqi a)
end Erdos274.DivisorWeight
