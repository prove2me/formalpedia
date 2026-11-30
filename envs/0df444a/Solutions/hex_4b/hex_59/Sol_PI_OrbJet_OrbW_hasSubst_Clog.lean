-- Prove2me | solution 1 for PI.OrbJet.OrbW.hasSubst_Clog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:21:44.787232+00:00
-- url     : https://prove2.me/submissions/e832236a-28ef-4e8e-9ee9-d17f48ad0abe

import Definitions.hex_50.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_ConstantCoeffZeroOfVanishing
import Definitions.hex_40.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_RestrictedJetEquation
import Theorems.hex_16.hex_99.Thm_PI_OrbJet_OrbW_cc_logPl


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
open PI PI.OrbJet PI.OrbJet.OrbW
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbShared
namespace PI.OrbJet.OrbW
theorem _root_.solution (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (ep : ℂ_[p]) :
    HasSubst (fun v : Pl D × Fin N0 × Fin N1 => C ep * logPl D p v) := MvPowerSeries.hasSubst_of_constantCoeff_zero (fun v => by rw [map_mul, cc_logPl, mul_zero])
end PI.OrbJet.OrbW
