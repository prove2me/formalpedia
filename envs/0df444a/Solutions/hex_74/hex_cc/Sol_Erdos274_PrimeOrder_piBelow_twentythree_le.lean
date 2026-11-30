-- Prove2me | solution 1 for Erdos274.PrimeOrder.piBelow_twentythree_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:18:45.038959+00:00
-- url     : https://prove2.me/submissions/a14ddd66-8889-4ad5-a6f3-61090e530f63

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_9a.hex_3c.Thm_Erdos274_PrimeOrder_piBelow_twentythree

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution : piBelow 23 ≤ 59 / 10 := by
  rw [piBelow_twentythree]; norm_num
end Erdos274.PrimeOrder
