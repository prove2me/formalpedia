-- Prove2me | solution 1 for PI.PhNormUnits.UnitaryGroupMassFormula.norm_units_substitution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:09:03.014075+00:00
-- url     : https://prove2.me/submissions/301e9eae-51a7-4f49-a34c-0bba0a519178

import Mathlib
import Definitions.hex_41.hex_8d.Def_Formalism_PeriodIntegrals_PhNormUnits
import Definitions.hex_a7.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_Development
import Definitions.hex_99.hex_73.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTerBis
import Definitions.hex_a7.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_NormUnitsSubstitution
import Theorems.hex_b0.hex_d3.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_PAdicPowerSeriesCoefficients_integral_subst
import Theorems.hex_75.hex_cf.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_PAdicPowerSeriesCoefficients_simeq_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Filter Topology
open PI PI.PhNormUnits PI.PhNormUnits.UnitaryGroupMassFormula
open PI.PhNormUnits
open PAdicPowerSeriesCoefficients
namespace PI.PhNormUnits.UnitaryGroupMassFormula
theorem _root_.solution : CalcSubst := by
  intro p _ σ τ _ a ha0 haI
  exact ⟨fun f g h => simeq_subst a ha0 haI h, fun f hf => integral_subst a ha0 haI hf⟩
end PI.PhNormUnits.UnitaryGroupMassFormula
