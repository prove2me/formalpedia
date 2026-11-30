-- Prove2me | solution 1 for Erdos274.DivisorWeight.W_univ_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:07.352787+00:00
-- url     : https://prove2.me/submissions/7128e562-93f6-496c-9595-8b124e8ae016

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_57.hex_c5.Thm_Erdos274_DivisorWeight_one_sub_ratio_inv
public import Theorems.hex_33.hex_e6.Thm_Erdos274_ExpWeight_W_univ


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
theorem _root_.solution : W (ratio q) univ = (PiN q : ℝ≥0∞) := by
  rw [W_univ, PiN, ENNReal.ofNNReal_finsetProd]
  exact Finset.prod_congr rfl fun i _ ↦ one_sub_ratio_inv hq i
end Erdos274.DivisorWeight
