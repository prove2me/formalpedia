-- Prove2me | solution 2 for GroundTheory.Global.variableChangePoint_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:37:27.159532+00:00
-- url     : https://prove2.me/submissions/e28faa64-ea0b-4882-bc9c-6ac20a639e6f

import Mathlib
import Definitions.hex_17.hex_24.Def_GroundTheory_GlobalFields_ComplexMultiplication_VariableChangePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open WeierstrassCurve
variable {F : Type*} [Field F]
theorem solution (C : VariableChange F) {W W' : WeierstrassCurve F}
    (hC : C • W = W') : variableChangePoint C hC .zero = .zero := by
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
  | (try unfold variableChangePoint; try unfold zero; first | rfl | simp_all | ring | omega | grind | aesop)
