-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.PhSchurConv.Main.star_inner
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:55:10.16271+00:00
-- url     : https://prove2.me/submissions/bc0b2163-e85b-4a23-ac86-794c2a03c535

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
