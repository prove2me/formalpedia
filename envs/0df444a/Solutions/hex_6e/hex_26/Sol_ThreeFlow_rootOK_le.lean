-- Prove2me | solution 1 for ThreeFlow.rootOK_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:02:01.358982+00:00
-- url     : https://prove2.me/submissions/8fea88e0-df0f-4e53-9ebc-c4f24106fd16

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
namespace ThreeFlow
theorem _root_.solution {d : ℕ} {b : ZMod 3} (h : RootOK d b) : d ≤ 7 := by
  rcases h with h | h | h <;> omega
end ThreeFlow
