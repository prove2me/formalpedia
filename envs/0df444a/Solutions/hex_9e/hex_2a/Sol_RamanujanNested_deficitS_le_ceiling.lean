-- Prove2me | solution 1 for RamanujanNested.deficitS_le_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:00:02.435436+00:00
-- url     : https://prove2.me/submissions/f24a5964-dbec-4ed7-ac5b-b706ffe5e482

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_bc.hex_ef.Thm_RamanujanNested_limitValNS_ge_one

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {N : ℝ} (hN : 2 ≤ N) :
    deficitS n N ≤ N - 1 := by
  unfold deficitS; linarith [limitValNS_ge_one hn hN]
end RamanujanNested
