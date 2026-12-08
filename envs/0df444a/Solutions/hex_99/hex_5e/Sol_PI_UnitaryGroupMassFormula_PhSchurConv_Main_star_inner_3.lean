-- Prove2me | solution 3 for PI.UnitaryGroupMassFormula.PhSchurConv.Main.star_inner
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:49.289219+00:00
-- url     : https://prove2.me/submissions/88ec6423-6f0c-4d2d-b563-35d6cf17303b

import Mathlib
import Definitions.hex_88.hex_46.Def_Formalism_PeriodIntegrals_PhSchurConv
import Definitions.hex_ab.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SchurConvolution_MapMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PhSchurConv PI.UnitaryGroupMassFormula.PhSchurConv.Main
open PI.PhSchurConv
theorem solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (a b : H) :
    star ⟪a, b⟫_ℂ = ⟪b, a⟫_ℂ := by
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
  | (try unfold star; first | rfl | ring | abel | norm_num | simp_all | grind)
