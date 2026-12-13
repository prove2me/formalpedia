-- Prove2me | solution 2 for NRR.TopBottomSeparator.signedDistanceMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:46.092499+00:00
-- url     : https://prove2.me/submissions/d51a7ae0-452a-437b-af37-3a2ec9a25c12

import Mathlib
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [MetricSpace X] [Nonempty X]
theorem solution
    (S : TopBottomSeparator X)
    (z : X × SignedInterval) :
    S.signedDistanceMap z = S.signedDistance z := by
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
  | (try unfold S.signedDistanceMap; try unfold S.signedDistance; first | rfl | simp_all | ring | omega | grind | aesop)
