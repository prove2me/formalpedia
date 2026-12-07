-- Prove2me | solution 2 for PI.GalTorsConj.W.incAdj_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:14:30.549883+00:00
-- url     : https://prove2.me/submissions/4263180c-e623-469f-ae92-8bd8399eb655

import Mathlib
import Definitions.hex_97.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_MulDefs
import Definitions.hex_06.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_IncAdjInclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GalTorsConj PI.GalTorsConj.W
open Polynomial
theorem solution (M M₁ : IntermediateField ℚ ℂ) (h : M ≤ M₁) (x : M) :
    incAdj M M₁ (IntermediateField.inclusion h x) = algebraMap M _ x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
