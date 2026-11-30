-- Prove2me | solution 1 for PI.PhNormUnits.UnitaryGroupMassFormula.target_of_calc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:07:02.024052+00:00
-- url     : https://prove2.me/submissions/0fb75621-4239-4aab-9986-3b2a64fd781d

import Mathlib
import Definitions.hex_41.hex_8d.Def_Formalism_PeriodIntegrals_PhNormUnits
import Definitions.hex_a7.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_Development
import Definitions.hex_4a.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_ConstantCoeffFormalSMul
import Definitions.hex_15.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_TendstoCoeffOfCont
import Definitions.hex_12.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_ConstantCoeffVar
import Definitions.hex_19.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_SimeqSubst1
import Definitions.hex_dd.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_StepUnitsOf
import Definitions.hex_75.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_TraceAt
import Definitions.hex_a7.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_NormUnitsSubstitution
import Definitions.hex_34.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_NormUnitsOfCalculation
import Theorems.hex_90.hex_2a.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_stepTrace_of
import Theorems.hex_76.hex_ac.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_stepSum_of
import Theorems.hex_ed.hex_d2.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_stepAll_of
import Theorems.hex_3f.hex_2c.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_stepUnits_of
import Theorems.hex_b7.hex_ad.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_target_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.PhNormUnits PI.PhNormUnits.UnitaryGroupMassFormula
open PI.PhNormUnits
namespace PI.PhNormUnits.UnitaryGroupMassFormula
theorem _root_.solution (hE : CalcEquiv) (hSub : CalcSubst) (hC : CalcClosed) (hD : NatDense)
    (hZ : CalcZpScale) : Target :=
  target_of_steps (stepUnits_of hE hSub hC hD) (stepAll_of hE hSub) (stepTrace_of hE hSub hC hD hZ)
    (stepSum_of hE hSub)
end PI.PhNormUnits.UnitaryGroupMassFormula
