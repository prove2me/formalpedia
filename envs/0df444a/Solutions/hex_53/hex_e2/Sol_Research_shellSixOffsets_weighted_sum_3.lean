-- Prove2me | solution 3 for Research.shellSixOffsets_weighted_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:32:08.037279+00:00
-- url     : https://prove2.me/submissions/9ebf8b4f-be47-465e-8272-acf9595f3f74

module
public import Definitions.hex_51.hex_0b.Def_Research_TriangularShells
public import Definitions.hex_a3.hex_00.Def_Research_GlobalShellSix
set_option autoImplicit true
@[expose] public section
public section
open Research
set_option maxRecDepth 100000
attribute [local instance] Research.prodLexLinearOrder
theorem solution :
    ∑ d ∈ shellSixOffsets,
      (365 - d.1.natAbs) * (365 - d.2.natAbs) = 16786618 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold shellSixOffsets; try unfold natAbs; first | rfl | ring | abel | norm_num | simp_all | grind)
