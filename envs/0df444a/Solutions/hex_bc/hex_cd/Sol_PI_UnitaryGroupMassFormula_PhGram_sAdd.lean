-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PhGram.sAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:31:44.81188+00:00
-- url     : https://prove2.me/submissions/2fc61d5e-18cf-48b4-8b21-1d2b93c21dea

import Mathlib
import Definitions.hex_ed.hex_b4.Def_Formalism_PeriodIntegrals_FglGram
import Definitions.hex_a7.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_NormUnitsSubstitution
import Definitions.hex_61.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_IntegralSubst
import Theorems.hex_12.hex_1b.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_PAdicPowerSeriesCoefficients_simeq_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Classical
namespace PI.UnitaryGroupMassFormula.PhGram
open PI.FglGram
variable {p : ℕ} [Fact p.Prime]
section Calc
open PI.PhNormUnits.UnitaryGroupMassFormula.PAdicPowerSeriesCoefficients
private theorem simeq_iff_lemma {σ : Type*} (f g : MvPowerSeries σ ℂ_[p]) :
    Simeq f g ↔ PI.PhNormUnits.Simeq f g := Iff.rfl
end Calc
end PI.UnitaryGroupMassFormula.PhGram
end
end

set_option autoImplicit false
noncomputable section
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PhGram
open PI.FglGram
variable {p : ℕ} [Fact p.Prime]
open PI.PhNormUnits.UnitaryGroupMassFormula.PAdicPowerSeriesCoefficients
namespace PI.UnitaryGroupMassFormula.PhGram
theorem _root_.solution {σ : Type*} {f g h k : MvPowerSeries σ ℂ_[p]} (h1 : Simeq f g) (h2 : Simeq h k) :
    Simeq (f + h) (g + k) := by
  exact (simeq_iff_lemma _ _).2 (simeq_add ((simeq_iff_lemma _ _).1 h1) ((simeq_iff_lemma _ _).1 h2))
end PI.UnitaryGroupMassFormula.PhGram
