-- Prove2me | solution 3 for Research.shellSixOffsets_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:52.210989+00:00
-- url     : https://prove2.me/submissions/7b28e11a-8ade-4f80-b53d-60b7cce825ba

module
public import Definitions.hex_51.hex_0b.Def_Research_TriangularShells
public import Definitions.hex_a3.hex_00.Def_Research_GlobalShellSix
set_option autoImplicit true
@[expose] public section
public section
open Research
set_option maxRecDepth 100000
attribute [local instance] Research.prodLexLinearOrder
theorem solution : shellSixOffsets.card = 128 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold shellSixOffsets.card; first | rfl | omega | ring | norm_num | simp_all | grind)
