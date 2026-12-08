-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.tailShiftPreimageUnivEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:03:11.776992+00:00
-- url     : https://prove2.me/submissions/e8489311-e7a2-484a-9d28-63d521d5f384

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) :
    ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (Set.univ : Set (NNReal × ExcursionMarkV2)) = Set.univ) := by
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
  | (try unfold ExcursionMarkV2; try unfold Set.univ; first | rfl | ring | abel | norm_num | simp_all | grind)
