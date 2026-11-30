-- Prove2me | solution 1 for PI.OrbJet.OrbW.hasSubst_Cjet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:21:43.907101+00:00
-- url     : https://prove2.me/submissions/bacbeaca-4256-4568-afce-190bc797b8a4

import Definitions.hex_50.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_ConstantCoeffZeroOfVanishing
import Definitions.hex_40.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_RestrictedJetEquation
import Theorems.hex_39.hex_ce.Thm_PI_OrbJet_OrbW_cc_jetLogG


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
theorem _root_.solution (l d : ℕ) [Fact l.Prime] [NeZero d] {N0 N1 : ℕ} (ep : ℂ_[l]) :
    HasSubst (fun v : ZMod d × Fin N0 × Fin N1 => C ep * jetLogG l d v) := MvPowerSeries.hasSubst_of_constantCoeff_zero (fun v => by rw [map_mul, cc_jetLogG, mul_zero])
end PI.OrbJet.OrbW
