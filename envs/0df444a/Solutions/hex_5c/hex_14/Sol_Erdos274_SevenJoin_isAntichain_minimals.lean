-- Prove2me | solution 1 for Erdos274.SevenJoin.isAntichain_minimals
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:26.144976+00:00
-- url     : https://prove2.me/submissions/eaeed659-1aab-4b55-9c7f-f841ecf0a998

module
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Theorems.hex_16.hex_3b.Thm_Erdos274_SevenJoin_mem_minimals

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {ι : Type*}
namespace Erdos274.SevenJoin
theorem _root_.solution (S : Finset (ι → ℕ)) :
    IsAntichain (· ≤ ·) (minimals S : Set (ι → ℕ)) := by
  intro x hx y hy hxy hle
  exact hxy ((mem_minimals.mp hy).2 x (mem_minimals.mp hx).1 hle)
end Erdos274.SevenJoin
