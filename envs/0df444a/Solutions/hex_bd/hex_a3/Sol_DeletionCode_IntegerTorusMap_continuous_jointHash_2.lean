-- Prove2me | solution 2 for DeletionCode.IntegerTorusMap.continuous_jointHash
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:39:21.743936+00:00
-- url     : https://prove2.me/submissions/09d74bc7-3055-40ca-8896-747cafa133d0

import Definitions.hex_e9.hex_87.Def_DeletionCode_CircleHash
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Group.Basic
import Definitions.hex_1a.hex_c4.Def_DeletionCode_IntegerTorusMap
set_option autoImplicit true
open DeletionCode DeletionCode.IntegerTorusMap
open scoped BigOperators Matrix
open CircleHash
variable {I J : Type*} [Fintype I]
theorem solution (w : J → I → ℤ) : Continuous (jointHash w) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
