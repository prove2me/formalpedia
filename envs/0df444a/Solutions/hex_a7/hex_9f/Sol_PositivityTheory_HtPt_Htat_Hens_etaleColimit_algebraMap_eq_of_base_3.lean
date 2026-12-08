-- Prove2me | solution 3 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.algebraMap_eq_of_base
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:06.275137+00:00
-- url     : https://prove2.me/submissions/f5adfcc8-8078-4c9b-9d15-2c0a022e8190

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
open PointedEtale
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
variable {R K}
theorem solution : algebraMap R (etaleColimit R K) = of base := by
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
  | (try unfold algebraMap; try unfold etaleColimit; try unfold base; first | rfl | ring | abel | norm_num | simp_all | grind)
