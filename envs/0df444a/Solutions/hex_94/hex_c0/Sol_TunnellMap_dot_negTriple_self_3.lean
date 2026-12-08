-- Prove2me | solution 3 for TunnellMap.dot_negTriple_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:47:05.16033+00:00
-- url     : https://prove2.me/submissions/fd3e1582-4fe0-4bea-b07c-eb4e85209411

import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Definitions.hex_81.hex_3e.Def_TunnellMap_ReducedBasisBound
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
set_option autoImplicit true
open TunnellMap
open OrderedGenerator
theorem solution (u : Triple) : dot (negTriple u) (negTriple u) = dot u u := by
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
  | (try unfold dot; try unfold negTriple; first | rfl | simp_all | ring | omega | grind | aesop)
