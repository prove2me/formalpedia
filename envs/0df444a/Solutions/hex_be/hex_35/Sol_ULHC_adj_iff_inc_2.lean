-- Prove2me | solution 2 for ULHC.adj_iff_inc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:44:04.161269+00:00
-- url     : https://prove2.me/submissions/efc5d7c6-a42c-4799-9cee-a19d6b3f2712

import Definitions.hex_63.hex_c5.Def_ULHC_Planar
import Definitions.hex_04.hex_c2.Def_ULHC_Graph
set_option autoImplicit true
open ULHC
open Finset Classical
theorem solution {F : Finset Edge} {x y : Pt} :
    Adj F x y ↔ ∃ e ∈ F, (e.p = x ∧ e.q = y) ∨ (e.p = y ∧ e.q = x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
