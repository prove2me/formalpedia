-- Prove2me | solution 3 for QEC.Coding.BDL26RZCohomology.oddCocycle_value
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:56.792462+00:00
-- url     : https://prove2.me/submissions/e5a4950a-a6fd-40b9-b0f8-c41cfee20dc8

import Definitions.hex_a1.hex_85.Def_QEC_Coding_FiniteAlternatingConstruction_RZCohomology_Equivalence
import Definitions.hex_87.hex_ae.Def_QEC_Coding_FiniteAlternatingConstruction_IndexedDecoder
import Definitions.hex_aa.hex_e1.Def_QEC_Coding_FiniteAlternatingConstruction_RZCohomology_Indexed
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RZCohomology
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26AlternatingCochain
open BDL26ReplacementCochainMaps
open BDL26RZMap1CoordinateBridge
open scoped Classical
universe u
theorem solution (S : OddScale) (k : Nat)
    (v : Cocycle (state S (2 * k + 1)).presentation) :
    (oddCocycle S k v).1 = stepMap1 S (2 * k + 1) v.1 := by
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
  | (try unfold oddCocycle; try unfold stepMap1; first | rfl | ring | abel | norm_num | simp_all | grind)
