-- Prove2me | solution 1 for RamanujanNested.deficit_le_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:06:38.431484+00:00
-- url     : https://prove2.me/submissions/0066650f-8a4b-4ab6-bbe8-6535a0c33728

module
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_38.hex_00.Def_RamanujanNested_HerschfeldClosure
public import Theorems.hex_96.hex_b1.Thm_RamanujanNested_limitVal_ge_one

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {N : ℝ} (hN : 2 ≤ N) : deficit N ≤ N - 1 := by
  unfold deficit; linarith [limitVal_ge_one hN]
end RamanujanNested
