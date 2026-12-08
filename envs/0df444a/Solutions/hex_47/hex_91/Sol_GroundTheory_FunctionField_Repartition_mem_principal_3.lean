-- Prove2me | solution 3 for GroundTheory.FunctionField.Repartition.mem_principal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:16:13.943864+00:00
-- url     : https://prove2.me/submissions/03559615-c23c-4aea-94d3-eff2c85976ba

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
open GroundTheory.FunctionField.Repartition
theorem solution {a : Repartition k K} : a ∈ principal k K ↔ ∃ x : K, diag x = a := by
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
  | (try unfold diag; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
