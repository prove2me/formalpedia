-- Prove2me | solution 1 for SumsDifferences.pairCeilingExponents_bddBelow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:36.933838+00:00
-- url     : https://prove2.me/submissions/6f20b191-c544-4628-916b-f3bc8fadc233

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Theorems.hex_55.hex_5d.Thm_SumsDifferences_one_le_of_pair_ceiling

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
namespace SumsDifferences
theorem _root_.solution : BddBelow pairCeilingExponents :=
  ⟨1, fun _ h => one_le_of_pair_ceiling h⟩
end SumsDifferences
