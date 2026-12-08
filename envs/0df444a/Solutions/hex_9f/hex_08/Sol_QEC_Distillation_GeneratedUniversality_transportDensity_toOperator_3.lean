-- Prove2me | solution 3 for QEC.Distillation.GeneratedUniversality.transportDensity_toOperator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:45:36.440486+00:00
-- url     : https://prove2.me/submissions/ac1d51f4-0c88-4545-b7a5-a42023081dc9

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
  | (try unfold transportDensity; try unfold rho; try unfold toOperator; first | rfl | ring | abel | norm_num | simp_all | grind)
