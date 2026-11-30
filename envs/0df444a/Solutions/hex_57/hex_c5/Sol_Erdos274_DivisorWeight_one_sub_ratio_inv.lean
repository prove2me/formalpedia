-- Prove2me | solution 1 for Erdos274.DivisorWeight.one_sub_ratio_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:08:15.202908+00:00
-- url     : https://prove2.me/submissions/78c0ea8b-ed9d-47de-bdd0-85ebf765b9b8

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_0e.hex_90.Thm_Erdos274_DivisorWeight_ratioN_lt_one

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}
namespace Erdos274.DivisorWeight
theorem _root_.solution (hq : ∀ i, (q i).Prime) (i : ι) :
    (1 - ratio q i)⁻¹ = (((1 - ratioN q i)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have h1 : (1 : ℝ≥0) - ratioN q i ≠ 0 := (tsub_pos_of_lt (ratioN_lt_one hq i)).ne'
  rw [ratio, ← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_inv h1]
end Erdos274.DivisorWeight
