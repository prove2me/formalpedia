-- Prove2me | solution 1 for PI.OrbJet.killCompl_expS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:17:58.024328+00:00
-- url     : https://prove2.me/submissions/8d919580-4fa7-4812-bd7a-689e63d5e321

import Definitions.hex_71.hex_06.Def_Formalism_PeriodIntegrals_OrbRestrOne
import Definitions.hex_b1.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_KillSubst
import Definitions.hex_af.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitRestrictionDegreeOne_Lemmas
import Theorems.hex_03.hex_03.Thm_PI_OrbShared_killCompl_subst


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
theorem _root_.solution {τ υ : Type*} {K : Type*} [Field K] [CharZero K] (e : υ ↪ τ)
    (f : MvPowerSeries τ K) (hf : constantCoeff f = 0) :
    killCompl e (OJ.expS K f) = OJ.expS K (killCompl e f) := by
  unfold OJ.expS PowerSeries.subst
  rw [PI.OrbShared.killCompl_subst e (PowerSeries.HasSubst.const (PowerSeries.HasSubst.of_constantCoeff_zero hf))]
end PI.OrbJet
