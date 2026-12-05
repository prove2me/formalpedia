-- Prove2me | solution 1 for GlobalTheory.T.admissiblePeriodZero_of_classPeriodDecomposition_all
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:10:37.962389+00:00
-- url     : https://prove2.me/submissions/1059d649-17f4-4ed7-99db-41cf7f10a572

import Mathlib
import Definitions.hex_8f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissiblePeriodZeroOfClassPeriodDecompositionAl
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_57.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissiblePeriodZeroOfClassPeriodDecompositionAlStatement
import Theorems.hex_7c.hex_5f.Thm_GlobalTheory_PerRed_periodClassSumWeyl_of_forall_perDec0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Forms
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, (∀ u, Formalism.MainNotions.RT.PeriodPointConditions.PerDec0 D u) → Formalism.MainNotions.WeightDegreeSizes.PeriodClassSumWeyl D := by
  first | exact @GlobalTheory.PerRed.periodClassSumWeyl_of_forall_perDec0 | exact GlobalTheory.PerRed.periodClassSumWeyl_of_forall_perDec0 | (intros; apply GlobalTheory.PerRed.periodClassSumWeyl_of_forall_perDec0 <;> assumption)
