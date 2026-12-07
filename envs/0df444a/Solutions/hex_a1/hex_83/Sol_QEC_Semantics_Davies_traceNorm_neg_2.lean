-- Prove2me | solution 2 for QEC.Semantics.Davies.traceNorm_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:32:01.134758+00:00
-- url     : https://prove2.me/submissions/5086a01a-bb18-4541-a452-91fd2b8ffdd3

import Definitions.hex_9e.hex_04.Def_QEC_Semantics_Dynamics_FourBlockGenerator
import Definitions.hex_00.hex_83.Def_QEC_Semantics_Dynamics_Davies_TraceBound
import Theorems.hex_2c.hex_4a.Thm_QEC_Semantics_traceNorm_neg
attribute [local simp] QEC.Semantics.traceNorm_neg


set_option autoImplicit false
open QEC QEC.Semantics QEC.Semantics.Davies
open Classical
open scoped BigOperators
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteQuantumSystem V] [Nontrivial V]
variable {κ : Type*} [Fintype κ]
theorem solution (F : Operator V) : traceNorm (-F) = traceNorm F := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
