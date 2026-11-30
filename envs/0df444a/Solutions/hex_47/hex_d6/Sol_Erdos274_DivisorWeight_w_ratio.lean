-- Prove2me | solution 1 for Erdos274.DivisorWeight.w_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:31.516079+00:00
-- url     : https://prove2.me/submissions/56e4f29a-8767-4dc8-88db-4cc5af8153dd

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
variable (hqi : Function.Injective q)
include hqi
omit hq hqi
namespace Erdos274.DivisorWeight
theorem _root_.solution (b : ι → ℕ) :
    w (ratio q) b = ((((∏ i, q i ^ b i : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rw [Nat.cast_prod, ← Finset.prod_inv_distrib, ENNReal.ofNNReal_finsetProd, w]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ratio, ratioN, Nat.cast_pow, ← ENNReal.coe_pow, inv_pow]
end Erdos274.DivisorWeight
