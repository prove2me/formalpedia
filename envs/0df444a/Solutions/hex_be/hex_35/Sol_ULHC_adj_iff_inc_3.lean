-- Prove2me | solution 3 for ULHC.adj_iff_inc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T17:59:59.953995+00:00
-- url     : https://prove2.me/submissions/8e9d4d3b-9aab-4278-9068-ab0277f1407a

import Definitions.hex_63.hex_c5.Def_ULHC_Planar
import Definitions.hex_04.hex_c2.Def_ULHC_Graph
set_option autoImplicit true
open ULHC
open Finset Classical
theorem solution {F : Finset Edge} {x y : Pt} :
    Adj F x y ↔ ∃ e ∈ F, (e.p = x ∧ e.q = y) ∨ (e.p = y ∧ e.q = x) := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold Adj; try unfold e.p; try unfold e.q; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
