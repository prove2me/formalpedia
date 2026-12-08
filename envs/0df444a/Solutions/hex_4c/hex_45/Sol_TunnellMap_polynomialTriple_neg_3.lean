-- Prove2me | solution 3 for TunnellMap.polynomialTriple_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:48:11.024036+00:00
-- url     : https://prove2.me/submissions/527a6246-988d-45eb-bd2a-c35134072bb5

import Definitions.hex_45.hex_ea.Def_TunnellMap_AffineLattice
import Definitions.hex_a4.hex_52.Def_TunnellMap_Antipodal
import Definitions.hex_a4.hex_0b.Def_TunnellMap_PrimitiveDirection
set_option autoImplicit true
open TunnellMap
open Polynomial
theorem solution (f : ℤ[X]) :
    polynomialTriple (-f) = negTriple (polynomialTriple f) := by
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
  | (try unfold polynomialTriple; try unfold negTriple; first | rfl | omega | ring | norm_num | simp_all | grind)
