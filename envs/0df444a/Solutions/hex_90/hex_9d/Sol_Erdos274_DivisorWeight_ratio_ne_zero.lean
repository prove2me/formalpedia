-- Prove2me | solution 1 for Erdos274.DivisorWeight.ratio_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:09.014877+00:00
-- url     : https://prove2.me/submissions/398c7ea2-8e83-4e4d-af64-df6333820c00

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
namespace Erdos274.DivisorWeight
theorem _root_.solution (hq : ∀ i, (q i).Prime) (i : ι) : ratio q i ≠ 0 := by
  rw [ratio, ENNReal.coe_ne_zero, ratioN]
  exact inv_ne_zero (by exact_mod_cast (hq i).ne_zero)
end Erdos274.DivisorWeight
