-- Prove2me | solution 2 for Research.shellSixOffsets_weighted_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:35:50.080396+00:00
-- url     : https://prove2.me/submissions/860e42a9-2692-43c5-9802-a029cc518f9c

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
  first | rfl | exact Iff.rfl | (ext; rfl)
