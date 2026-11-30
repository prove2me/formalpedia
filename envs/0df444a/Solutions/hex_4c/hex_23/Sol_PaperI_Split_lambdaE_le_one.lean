-- Prove2me | solution 1 for PaperI.Split.lambdaE_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:51:25.741722+00:00
-- url     : https://prove2.me/submissions/624d9fd8-4ca2-44f2-95db-ac8ca9e14c24

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution (e : CliqueEdge G) : lambdaE G e ≤ 1 := by
  unfold Split.lambdaE
  split_ifs <;> norm_num
end PaperI.Split
