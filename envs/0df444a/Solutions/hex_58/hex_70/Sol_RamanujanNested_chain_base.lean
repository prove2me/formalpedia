-- Prove2me | solution 1 for RamanujanNested.chain_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:01:04.03858+00:00
-- url     : https://prove2.me/submissions/80014e2d-d22f-4f9e-9076-39e2f92c9366

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (N d : ℕ) : chainClosedForm N (d + 1) = (N : ℝ) + (d : ℝ) := by
  unfold chainClosedForm
  push_cast
  ring
end RamanujanNested
