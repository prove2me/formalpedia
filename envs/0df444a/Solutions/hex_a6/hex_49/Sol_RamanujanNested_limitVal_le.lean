-- Prove2me | solution 1 for RamanujanNested.limitVal_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:00:31.782438+00:00
-- url     : https://prove2.me/submissions/9e7bccf4-e9e9-4f7f-bfc2-c2e6b9e4ceaa

module
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_38.hex_00.Def_RamanujanNested_HerschfeldClosure
public import Theorems.hex_ba.hex_c6.Thm_RamanujanNested_classicalCoeff_bounded


set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {N : ℝ} (hN : 2 ≤ N) : limitVal N ≤ N := by
  apply ciSup_le
  intro d
  exact (classicalCoeff_bounded (by linarith) d).2
end RamanujanNested
