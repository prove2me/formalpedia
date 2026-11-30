-- Prove2me | solution 1 for Erdos274.DivisorWeight.Smooth.mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:55.075447+00:00
-- url     : https://prove2.me/submissions/58bd9440-2e85-484f-aeb8-e56216b44866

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
namespace Smooth
theorem _root_.solution {a b : ℕ} (ha : Smooth q a) (hb : Smooth q b) : Smooth q (a * b) := by
  refine ⟨Nat.mul_ne_zero ha.1 hb.1, fun p hp ↦ ?_⟩
  rw [Nat.primeFactors_mul ha.1 hb.1, Finset.mem_union] at hp
  rcases hp with hp | hp
  · exact ha.2 p hp
  · exact hb.2 p hp
end Smooth
end Erdos274.DivisorWeight
