-- Prove2me | solution 3 for GroundTheory.PAdicHodge.normInteger_eq_valued_integer
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:33:21.263368+00:00
-- url     : https://prove2.me/submissions/b4c00e27-9918-47b1-988d-fe99d930563c

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open NNReal
variable (K : Type*) [NormedField K] [IsUltrametricDist K]
variable {K}
open scoped NormedField
theorem solution : normInteger K = Valued.integer K := by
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
  | (try unfold normInteger; try unfold Valued.integer; first | rfl | ring | abel | norm_num | simp_all | grind)
