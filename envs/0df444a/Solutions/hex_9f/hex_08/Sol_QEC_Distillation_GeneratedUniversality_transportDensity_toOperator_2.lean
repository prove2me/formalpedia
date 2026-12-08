-- Prove2me | solution 2 for QEC.Distillation.GeneratedUniversality.transportDensity_toOperator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:15:48.209479+00:00
-- url     : https://prove2.me/submissions/d041e416-681a-4ae8-9723-89fde729db66

import Definitions.hex_6d.hex_0b.Def_QEC_Semantics_Core_Definitions
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.UnitaryGroup
import Definitions.hex_b8.hex_51.Def_QEC_Distillation_Universality_GeneratedUniversality
set_option autoImplicit false
noncomputable section
universe u
open QEC
open QEC.Distillation
open QEC.Distillation.GeneratedUniversality
open Semantics
open scoped Matrix.Norms.Elementwise
theorem solution {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
    (U : UnitaryTransport H H) (rho : DensityOperator H) :
    (transportDensity U rho).toOperator = U.conjOperator rho.toOperator := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
