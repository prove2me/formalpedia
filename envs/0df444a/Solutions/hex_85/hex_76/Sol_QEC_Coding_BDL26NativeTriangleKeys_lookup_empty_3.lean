-- Prove2me | solution 3 for QEC.Coding.BDL26NativeTriangleKeys.lookup_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:45:40.734333+00:00
-- url     : https://prove2.me/submissions/34a3e894-314a-4541-8ee0-66aa149f2aff

import Definitions.hex_34.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_NativePresentationGenerator
import Definitions.hex_d7.hex_17.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeTriangleKeys
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26NativeTriangleKeys
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RandomPerturbation
open BDL26DecodingGraph
theorem solution (c : Code) : lookupRowsQ c []=(none,1,0) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold lookupRowsQ; try unfold none; first | rfl | simp_all | ring | omega | grind | aesop)
