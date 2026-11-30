-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PhGram.sOfEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:37:26.493562+00:00
-- url     : https://prove2.me/submissions/796e4658-114f-42bb-98a7-b019b8b46315

import Mathlib
import Definitions.hex_ed.hex_b4.Def_Formalism_PeriodIntegrals_FglGram
import Definitions.hex_a7.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_NormUnitsSubstitution
import Definitions.hex_61.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_IntegralSubst
import Theorems.hex_06.hex_b2.Thm_PI_UnitaryGroupMassFormula_PhGram_sRefl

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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PhGram
open PI.FglGram
variable {p : ℕ} [Fact p.Prime]
open PI.PhNormUnits.UnitaryGroupMassFormula.PAdicPowerSeriesCoefficients
namespace PI.UnitaryGroupMassFormula.PhGram
theorem _root_.solution {σ : Type*} {f g : MvPowerSeries σ ℂ_[p]} (h : f = g) : Simeq f g := by
  subst h
  exact sRefl f
end PI.UnitaryGroupMassFormula.PhGram
