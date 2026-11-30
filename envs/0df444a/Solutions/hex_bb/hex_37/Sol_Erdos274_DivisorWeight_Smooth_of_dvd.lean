-- Prove2me | solution 1 for Erdos274.DivisorWeight.Smooth.of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:01:18.589074+00:00
-- url     : https://prove2.me/submissions/3115a96c-c542-4811-bd3e-3ee8302a49b5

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
theorem _root_.solution {n d : ℕ} (hn : Smooth q n) (hd : d ∣ n) : Smooth q d :=
  ⟨ne_zero_of_dvd_ne_zero hn.1 hd, fun p hp ↦ hn.2 p (Nat.primeFactors_mono hd hn.1 hp)⟩
end Smooth
end Erdos274.DivisorWeight
