-- Prove2me | solution 3 for GroundTheory.FunctionField.Divisor.mem_A
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:04:47.243986+00:00
-- url     : https://prove2.me/submissions/b4316a43-6968-401e-aa86-5139b81d7d23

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
open GroundTheory.FunctionField.Divisor
open Repartition
theorem solution {D : Divisor k K} {a : Repartition k K} :
    a ∈ A D ↔ ∀ v : Place k K, v.valuation (a v) ≤ WithZero.exp (D v) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Place; try unfold v.valuation; try unfold WithZero.exp; first | tauto | simp_all | grind | aesop)
