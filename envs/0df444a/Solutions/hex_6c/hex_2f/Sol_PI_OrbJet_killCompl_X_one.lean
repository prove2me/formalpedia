-- Prove2me | solution 1 for PI.OrbJet.killCompl_X_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:30:50.023918+00:00
-- url     : https://prove2.me/submissions/8ed6a52e-85c6-4562-af07-3dc82da92b6b

import Definitions.hex_71.hex_06.Def_Formalism_PeriodIntegrals_OrbRestrOne
import Definitions.hex_b1.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_KillSubst
import Definitions.hex_af.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitRestrictionDegreeOne_Lemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
open MvPowerSeries PI.OrbShared
variable {D : D7}
namespace PI.OrbJet
theorem _root_.solution (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (z : Pl D) (v : Pl D × Fin N0 × Fin N1) :
    killCompl (embOne z N0 N1) (X v : MvPowerSeries _ ℂ_[p]) =
      if v.1 = z then X ((0 : ZMod 1), v.2) else 0 := by
  split_ifs with h
  · have hv : v = embOne z N0 N1 ((0 : ZMod 1), v.2) := Prod.ext h rfl
    conv_lhs => rw [hv]
    rw [MvPowerSeries.killCompl_X]
  · apply MvPowerSeries.killCompl_X_eq_zero
    rintro ⟨w, hw⟩
    exact h (congrArg Prod.fst hw).symm
end PI.OrbJet
