-- Prove2me | solution 1 for SumsDifferences.theta_le_of_pair_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:01:39.885215+00:00
-- url     : https://prove2.me/submissions/69760a4d-9d04-40f1-a1d6-ef3851acad2e

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Theorems.hex_fe.hex_00.Thm_SumsDifferences_MultiScale_admissible_le_of_pairCeiling_multiscale
public import Theorems.hex_55.hex_5d.Thm_SumsDifferences_one_le_of_pair_ceiling

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
namespace SumsDifferences
theorem _root_.solution {lam : ℝ}
    (hpair : ∀ X Y : Finset ℤ, (#(X - Y) : ℝ) ≤ (#(X + Y) : ℝ) ^ lam) : theta ≤ 2 - 1 / lam := by
  have hlam := one_le_of_pair_ceiling hpair
  refine Real.sSup_le (fun _ ht =>
    MultiScale.admissible_le_of_pairCeiling_multiscale (C := 1) hlam one_pos
      (fun X Y => by simpa using hpair X Y) ht) ?_
  rw [sub_nonneg, div_le_iff₀ (by linarith)]
  linarith
end SumsDifferences
