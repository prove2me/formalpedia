-- Prove2me | solution 2 for SquareMaximality.Dual.card_rectangleDualVertex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:00:19.08536+00:00
-- url     : https://prove2.me/submissions/5cef122e-3f4d-489a-9fd4-f6d9872b7847

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
theorem solution (r s : ℕ) :
    Fintype.card (RectangleDualVertex r s) = (r - 1) * (s - 1) + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
