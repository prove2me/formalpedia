-- Prove2me | solution 1 for RamanujanNested.chainS_hits_target
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:03:35.676034+00:00
-- url     : https://prove2.me/submissions/9b6bedfc-07aa-45ca-81b5-9ddf5a79df2d

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
namespace RamanujanNested
theorem _root_.solution (N : ℕ) : chainClosedFormS N 1 = (N : ℝ) := by
  unfold chainClosedFormS; push_cast; ring
end RamanujanNested
