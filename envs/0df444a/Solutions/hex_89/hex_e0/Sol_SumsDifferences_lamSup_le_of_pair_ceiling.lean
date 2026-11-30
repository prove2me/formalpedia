-- Prove2me | solution 1 for SumsDifferences.lamSup_le_of_pair_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:33.003676+00:00
-- url     : https://prove2.me/submissions/7bde14dd-02e2-4c56-9888-3313107905ec

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Theorems.hex_b0.hex_f0.Thm_SumsDifferences_pairCeilingExponents_bddBelow

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
namespace SumsDifferences
theorem _root_.solution {lam : ℝ}
    (hpair : ∀ X Y : Finset ℤ, (#(X - Y) : ℝ) ≤ (#(X + Y) : ℝ) ^ lam) : lamSup ≤ lam :=
  csInf_le pairCeilingExponents_bddBelow hpair
end SumsDifferences
