-- Prove2me | solution 2 for QEC.Distillation.OneQubitMagic.hadamard_conj_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:05:00.373315+00:00
-- url     : https://prove2.me/submissions/a95c520b-bb61-42e8-9426-5c5df24f98d3

import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_fa.hex_4b.Def_QEC_Distillation_Universality_OneQubitClifford
set_option autoImplicit false
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open Semantics Semantics.Qubit
open scoped BigOperators
noncomputable section
theorem solution :
    hadamardTransport.conjOperator (1 : Operator QubitSpace) = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
