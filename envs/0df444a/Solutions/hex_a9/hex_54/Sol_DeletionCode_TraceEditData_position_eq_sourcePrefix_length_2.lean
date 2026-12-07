-- Prove2me | solution 2 for DeletionCode.TraceEditData.position_eq_sourcePrefix_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:50:12.48104+00:00
-- url     : https://prove2.me/submissions/e7b3cc5b-d03f-4287-9c94-6edd45b087f4

import Definitions.hex_99.hex_14.Def_DeletionCode_FiniteConflictGraph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Definitions.hex_a1.hex_ca.Def_DeletionCode_TraceEditData
set_option autoImplicit true
open DeletionCode DeletionCode.TraceEditData
open AlignmentTrace FiniteConflictGraph HeaderRecovery
open scoped BigOperators
theorem solution (trace : Trace) (c : EditColumn trace) :
    position trace c = (sourcePrefix trace c).length := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
